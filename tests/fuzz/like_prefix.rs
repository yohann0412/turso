//! Fuzzers for the index range of `x LIKE 'abc%'` and `x GLOB 'abc*'`.
//!
//! In `like_prefix_range_fuzz`, Turso gets an index on the pattern column.
//! SQLite gets the same tables with no index, so it never reads such a range
//! and is the oracle. In `like_prefix_written_order_fuzz`, the oracle of a
//! loop over the range is SQLite with a scan that reads the keys of the range
//! and runs the terms in the written order.

#[cfg(test)]
mod tests {
    use crate::helpers;
    use core_tester::common::{
        limbo_exec_rows, limbo_exec_rows_fallible, sqlite_exec_rows, TempDatabase,
    };
    use rand::seq::{IndexedRandom, SliceRandom};
    use rand::Rng;
    use rand_chacha::ChaCha8Rng;
    use rusqlite::types::Value;
    use std::collections::{BTreeMap, BTreeSet};
    use std::sync::Arc;

    const COLLATIONS: [&str; 3] = ["BINARY", "NOCASE", "RTRIM"];
    const GLOB_WILDCARDS: &[&str] = &["*", "*", "*", "?", "[a-c]", "[^a]"];
    const LIKE_WILDCARDS: &[&str] = &["%", "%", "_"];

    /// Letters in both cases and the characters next to them in ASCII, the
    /// wildcards and the escape characters of the patterns, a quote, `&` (the
    /// upper bound of a prefix that ends in `&` ends in a quote), 0x7F, digits,
    /// a space for RTRIM and a non-ASCII character.
    const ALPHABET: [char; 30] = [
        'a', 'b', 'c', 'd', 'z', 'A', 'B', 'C', 'Z', '@', '[', '`', '{', '%', '_', '*', '?', ']',
        '^', '-', '\\', '!', '~', '\'', '&', '\x7f', '0', '1', ' ', 'é',
    ];

    /// SQL literals of numbers, each with its text in a column that has no type.
    const NUMBERS: [(&str, &str); 6] = [
        ("0", "0"),
        ("12", "12"),
        ("-3", "-3"),
        ("1.5", "1.5"),
        ("1e3", "1000.0"),
        ("9e999", "Inf"),
    ];

    const MAX_ROWS: usize = 300;
    /// The rounds of `like_prefix_range_fuzz` when `FUZZ_MULTIPLIER` is 1.
    const ROUNDS: usize = 4;
    /// The statements of one round. It is high enough that `ROUNDS` rounds
    /// read a range in each class.
    const STATEMENTS: usize = 500;

    /// The keys of `like_prefix_written_order_fuzz`. For a key with `-` and the
    /// smallest integer, `abs(CAST(substr(key, 3) AS INTEGER))` fails.
    const WRITTEN_ORDER_KEYS: [&str; 19] = [
        "a",
        "ab",
        "abc",
        "abcd",
        "abce",
        "abXd",
        "abXe",
        "abd",
        "abx",
        "ABC",
        "aBcD",
        "Abxd",
        "ab-9223372036854775808",
        "AB-9223372036854775808",
        "aB-9223372036854775808",
        "Ab-9223372036854775808",
        "ab-5",
        "ac",
        "zz",
    ];
    /// The rounds of `like_prefix_written_order_fuzz` when `FUZZ_MULTIPLIER` is 1.
    const WRITTEN_ORDER_ROUNDS: usize = 16;
    const WRITTEN_ORDER_STATEMENTS: usize = 75;
    /// The kinds of terms of `term_that_can_fail`.
    const TERM_KINDS: usize = 13;

    struct Table {
        name: String,
        /// The declared type of `a`. Only a column with TEXT affinity has a range.
        column_type: &'static str,
        index_collation: &'static str,
        desc: bool,
        two_columns: bool,
        /// The text that each value of `a` is made from. Patterns are made
        /// from it too.
        texts: Vec<String>,
        /// The schema, for the message of a failure.
        ddl: String,
    }

    /// The table `t` of `like_prefix_written_order_fuzz`.
    struct WrittenOrderTable {
        ids: Vec<i64>,
        /// The values of `n` that are not NULL.
        ns: Vec<i64>,
        /// The statements that make the table, for the message of a failure.
        ddl: String,
    }

    /// A statement of `like_prefix_written_order_fuzz` and its statements for
    /// SQLite.
    struct WrittenOrderStatement {
        sql: String,
        /// The oracle: a scan that reads only the keys of the range and then
        /// runs the terms of `sql` in the written order.
        written_order: String,
        /// A scan of the table with the terms of `sql`, for the class of the
        /// statement.
        scan: String,
    }

    #[turso_macros::test(mvcc)]
    fn like_prefix_range_fuzz(db: TempDatabase) {
        let (mut rng, seed) = helpers::init_fuzz_test("like_prefix_range_fuzz");
        let builder = helpers::builder_from_db(&db);
        // By class: the statements with a prefix range in the plan, and all statements.
        let mut classes: BTreeMap<&str, (usize, usize)> = BTreeMap::new();
        let mut no_text_affinity = 0;

        let rounds = helpers::fuzz_iterations(ROUNDS);
        for round in 0..rounds {
            helpers::log_progress("like_prefix_range_fuzz", round, rounds, 10);
            let limbo_db = builder.clone().build();
            let limbo_conn = limbo_db.connect_limbo();
            let sqlite_conn = rusqlite::Connection::open_in_memory().unwrap();
            let tables = create_tables(&mut rng, &limbo_conn, &sqlite_conn);

            for _ in 0..STATEMENTS {
                // A table that never gives a range gets fewer statements.
                let table = tables
                    .choose_weighted(&mut rng, |table| {
                        match (table.column_type, table.index_collation, table.two_columns) {
                            ("TEXT", "BINARY" | "NOCASE", false) => 4,
                            _ => 1,
                        }
                    })
                    .unwrap();
                let name = &table.name;
                // Most statements use the operator that the index can serve: LIKE
                // for a NOCASE index, else GLOB.
                let glob = (table.index_collation == "NOCASE") != rng.random_bool(0.85);
                let sql = random_statement(&mut rng, table, glob);
                let eqp = format!("EXPLAIN QUERY PLAN {sql}");
                let plan = format!("{:?}", limbo_exec_rows(&limbo_conn, &eqp));
                let context = format!("seed: {seed}\n{}\n{sql}\n{plan}", table.ddl);

                // No statement has `a >= ..`, so only a pattern term gives this step.
                let range = plan.contains("a>=? AND a<?)");
                let text_affinity = table.column_type == "TEXT";
                if range {
                    assert!(
                        text_affinity,
                        "a column without TEXT affinity has a range\n{context}"
                    );
                    assert_eq!(
                        table.index_collation,
                        if glob { "BINARY" } else { "NOCASE" },
                        "the index is not in the order of the range\n{context}"
                    );
                    // The range is a key only on the first column of an index.
                    assert!(
                        !table.two_columns,
                        "the range comes after another key column\n{context}"
                    );
                }
                no_text_affinity += usize::from(!text_affinity);
                let ordered = sql.contains("ORDER BY");
                let descending = sql.contains(" DESC");
                let subquery = sql.contains("o.v");
                // With a sorter or a hash table, the read order of the loop does
                // not show in the rows.
                let ordered_range = range && !plan.contains("USE ");
                for (class, member, hit) in [
                    ("GLOB", glob, range),
                    ("LIKE", !glob, range),
                    ("DESC key", table.desc, range),
                    ("ORDER BY ASC", ordered && !descending, ordered_range),
                    ("ORDER BY DESC", ordered && descending, ordered_range),
                    (
                        "ORDER BY against the index",
                        ordered && descending != table.desc,
                        ordered_range,
                    ),
                    ("GROUP BY", sql.contains("GROUP BY"), ordered_range),
                    ("DISTINCT", sql.contains("DISTINCT"), ordered_range),
                    ("min or max", sql.contains("(a COLLATE"), range),
                    ("subquery", subquery, range),
                    ("UPDATE", sql.starts_with("UPDATE"), range),
                    ("DELETE", sql.starts_with("DELETE"), range),
                ] {
                    let (hits, members) = classes.entry(class).or_default();
                    *hits += usize::from(member && hit);
                    *members += usize::from(member);
                }

                if ordered {
                    helpers::assert_differential(&limbo_conn, &sqlite_conn, &sql, &context);
                } else if sql.starts_with("SELECT") {
                    assert_eq!(
                        sorted(limbo_exec_rows(&limbo_conn, &sql)),
                        sorted(sqlite_exec_rows(&sqlite_conn, &sql)),
                        "Turso and SQLite give different rows\n{context}"
                    );
                } else {
                    helpers::execute_on_both(&limbo_conn, &sqlite_conn, &sql, &context);
                    let table_rows =
                        format!("SELECT id, typeof(a), hex(a), k, n FROM {name} ORDER BY id");
                    helpers::assert_differential(&limbo_conn, &sqlite_conn, &table_rows, &context);
                }
            }
            assert_eq!(
                limbo_exec_rows(&limbo_conn, "PRAGMA integrity_check"),
                [[Value::Text("ok".to_string())]],
                "seed: {seed}\nround: {round}"
            );
        }

        println!(
            "like_prefix_range_fuzz: {} statements, {no_text_affinity} of them on a column without \
             TEXT affinity; (range plans, statements) by class: {classes:?}",
            rounds * STATEMENTS
        );
        // Without this, the test passes when no statement reads a range. In 100
        // runs at the size of CI (FUZZ_MULTIPLIER 0.5, 2 rounds), each class
        // read a range in 5 or more statements. DELETE, DISTINCT and GROUP BY
        // had a mean of 12 to 15 statements each, so one of them can read no
        // range by chance about one time in 100000 runs. With fewer rounds,
        // the test checks only their sum, which was 27 or more.
        let small = ["DELETE", "DISTINCT", "GROUP BY"];
        for (class, (hits, _)) in &classes {
            assert!(
                *hits > 0 || (rounds < ROUNDS && small.contains(class)),
                "no statement of the class {class:?} read a prefix range\nseed: {seed}\n{classes:?}"
            );
        }
        let small_hits: usize = small
            .iter()
            .filter_map(|class| classes.get(class))
            .map(|(hits, _)| hits)
            .sum();
        assert!(
            small_hits > 0,
            "no statement of the classes {small:?} read a prefix range\nseed: {seed}\n{classes:?}"
        );
    }

    /// Creates one table for each index collation, direction of the pattern
    /// column and key shape, some tables whose pattern column has no TEXT
    /// affinity, and the outer table `o` of the subqueries.
    fn create_tables(
        rng: &mut ChaCha8Rng,
        limbo_conn: &Arc<turso_core::Connection>,
        sqlite_conn: &rusqlite::Connection,
    ) -> Vec<Table> {
        let mut shapes = Vec::new();
        for index_collation in COLLATIONS {
            for direction in ["ASC", "DESC"] {
                for key in ["", "k, ", "k DESC, "] {
                    shapes.push(("TEXT", index_collation, direction, key));
                }
            }
        }
        for column_type in ["INT", "NUMERIC", ""] {
            for index_collation in ["BINARY", "NOCASE"] {
                shapes.push((column_type, index_collation, "ASC", ""));
            }
        }

        let mut tables = Vec::new();
        for (column_type, index_collation, direction, key) in shapes {
            let name = format!("t{}", tables.len());
            // The range needs the collation of the index, not of the column.
            let column_collation = COLLATIONS.choose(rng).unwrap();
            let create = format!(
                "CREATE TABLE {name} (id INTEGER PRIMARY KEY, a {column_type} COLLATE {column_collation}, k INT, n INT)"
            );
            let index = format!(
                "CREATE INDEX {name}_a ON {name} ({key}a COLLATE {index_collation} {direction})"
            );
            // A plan reads an index for an OR only if each branch has one. The
            // branch with `k = ..` has the other index if `k` is in its key.
            let index_n = format!("CREATE INDEX {name}_n ON {name} (n)");
            let mut texts = Vec::new();
            let mut rows = Vec::new();
            for id in 1..=rng.random_range(1..=MAX_ROWS) {
                let (a, text) = if column_type != "TEXT" && rng.random_bool(0.5) {
                    let (number, text) = NUMBERS.choose(rng).unwrap();
                    (number.to_string(), text.to_string())
                } else {
                    let text = random_text(rng, 0.6, 3);
                    (random_value(rng, &text), text)
                };
                let k = ["0", "1", "NULL"].choose(rng).unwrap();
                rows.push(format!("({id}, {a}, {k}, {})", rng.random_range(0..10)));
                texts.push(text);
            }
            let insert = format!("INSERT INTO {name} VALUES {}", rows.join(", "));

            let mut turso = [&create, &insert, &index, &index_n];
            // The inserts fill the index on `a`, or CREATE INDEX sorts the rows.
            if rng.random_bool(0.5) {
                turso.swap(1, 2);
            }
            for sql in turso {
                limbo_conn.execute(sql).unwrap();
            }
            for sql in [&create, &insert] {
                sqlite_conn.execute(sql, ()).unwrap();
            }
            tables.push(Table {
                name,
                column_type,
                index_collation,
                desc: direction == "DESC",
                two_columns: !key.is_empty(),
                texts,
                ddl: format!("{create}; {index}"),
            });
        }
        // The NULL makes `k = o.v` NULL in a subquery.
        for sql in [
            "CREATE TABLE o (id INTEGER PRIMARY KEY, v INT)",
            "INSERT INTO o VALUES (1, 0), (2, 1), (3, 2), (4, NULL)",
        ] {
            helpers::execute_on_both(limbo_conn, sqlite_conn, sql, "");
        }
        tables
    }

    /// `glob` chooses the operator of each pattern term of the statement.
    fn random_statement(rng: &mut ChaCha8Rng, table: &Table, glob: bool) -> String {
        let name = &table.name;
        let filter = random_where(rng, table, glob);
        let term = random_term(rng, table, glob);
        // The read order matters only in a result with text and BLOB values.
        // Most random patterns match too few rows for that.
        let ordered_filter = if rng.random_bool(0.6) {
            let key = if table.two_columns { "k = 1 AND " } else { "" };
            let pattern = if glob { "GLOB 'ab*'" } else { "LIKE 'ab%'" };
            format!("{key}a {pattern}")
        } else {
            filter.clone()
        };
        let correlated = match (rng.random_bool(0.2), table.two_columns) {
            (false, _) => format!("FROM {name} WHERE k = o.v AND {term}"),
            (true, false) => format!("FROM {name} WHERE n = o.v OR {term}"),
            (true, true) => format!("FROM {name} WHERE (k = o.v AND {term}) OR n = 3"),
        };
        match rng.random_range(0..100) {
            0..=4 => format!("SELECT count(*) FROM {name} WHERE {filter}"),
            5..=14 => format!("SELECT id FROM {name} WHERE {filter}"),
            // The index on `a` does not hold `n`, so the loop reads the table row.
            15..=24 => format!("SELECT id, n FROM {name} WHERE {filter}"),
            25..=40 => {
                let row = without_ties("a", table.index_collation);
                let direction = ["ASC", "DESC"].choose(rng).unwrap();
                let limit = match rng.random_range(0..3) {
                    0 => String::new(),
                    1 => format!(" LIMIT {}", rng.random_range(1..20)),
                    _ => format!(
                        " LIMIT {} OFFSET {}",
                        rng.random_range(1..20),
                        rng.random_range(1..10)
                    ),
                };
                format!(
                    "SELECT {row} FROM {name} WHERE {ordered_filter} ORDER BY a COLLATE {} {direction}{limit}",
                    table.index_collation
                )
            }
            41..=50 => {
                let [min, max] = ["min", "max"].map(|function| {
                    let value = format!("{function}(a COLLATE {})", table.index_collation);
                    without_ties(&value, table.index_collation)
                });
                let row = [&min, &max, &format!("{min}, {max}")][rng.random_range(0..3)].clone();
                format!("SELECT {row} FROM {name} WHERE {ordered_filter}")
            }
            // The next two find equal keys next to each other in the read order.
            51..=55 => format!(
                "SELECT {}, count(*) FROM {name} WHERE {ordered_filter} GROUP BY a COLLATE {}",
                without_ties("a", table.index_collation),
                table.index_collation
            ),
            56..=60 => format!(
                "SELECT {} FROM (SELECT DISTINCT a COLLATE {} AS v FROM {name} WHERE {ordered_filter})",
                without_ties("v", table.index_collation),
                table.index_collation
            ),
            61..=70 => format!("SELECT id FROM o WHERE EXISTS (SELECT 1 {correlated})"),
            71..=79 => format!("SELECT id, (SELECT count(*) {correlated}) FROM o"),
            80..=83 => format!("UPDATE {name} SET n = n + 1 WHERE {filter}"),
            // The next two move a row to the keys of the other pass of the loop:
            // text to BLOB, and BLOB to text that stays in the range of a prefix
            // `ab`. `n` shows a row that the loop writes two times.
            84..=87 => format!("UPDATE {name} SET n = n + 1, a = CAST(a AS BLOB) WHERE {filter}"),
            88..=91 => format!("UPDATE {name} SET n = n + 1, a = 'ab' || hex(a) WHERE {filter}"),
            _ => format!("DELETE FROM {name} WHERE {filter}"),
        }
    }

    /// The type and the bytes of `value`, in a form that is the same for all
    /// values that are equal in `collation`. SQL does not define the order of
    /// equal keys, or which of them a group returns, so they must give equal rows.
    fn without_ties(value: &str, collation: &str) -> String {
        let text = match collation {
            "NOCASE" => format!("upper({value})"),
            "RTRIM" => format!("rtrim({value})"),
            _ => value.to_string(),
        };
        format!(
            "typeof({value}), hex(CASE typeof({value}) WHEN 'text' THEN {text} ELSE {value} END)"
        )
    }

    /// A pattern term alone, with a second term or in an OR branch. An OR branch
    /// does not read the range, but the term must filter its rows.
    fn random_where(rng: &mut ChaCha8Rng, table: &Table, glob: bool) -> String {
        // A term on `k` makes the key of a two-column index, and the pattern
        // term is then a filter.
        let key = if table.two_columns {
            *[
                "k = 1 AND ",
                "k IS NULL AND ",
                "k = NULL AND ",
                "k IN (0, 1) AND ",
                "",
            ]
            .choose(rng)
            .unwrap()
        } else {
            ""
        };
        let term = format!("{key}{}", random_term(rng, table, glob));
        if rng.random_bool(0.8) {
            let second = [
                "",
                "",
                " AND n > 2",
                " AND a <> 'abc'",
                " AND a > 'ab'",
                " AND a < 'abz'",
                " AND a IN ('abc', 'abC', 'ab')",
            ];
            return format!("{term}{}", second.choose(rng).unwrap());
        }
        let mut disjuncts = [
            term,
            match rng.random_range(0..4) {
                0 => format!("n = {}", rng.random_range(0..10)),
                1 => format!("id = {}", rng.random_range(1..=MAX_ROWS)),
                2 => format!("n IN (1, {})", rng.random_range(2..10)),
                _ => format!("{key}{}", random_term(rng, table, glob)),
            },
        ];
        if rng.random_bool(0.5) {
            disjuncts.reverse();
        }
        disjuncts.join(" OR ")
    }

    fn random_term(rng: &mut ChaCha8Rng, table: &Table, glob: bool) -> String {
        // Most patterns are made from a value of the table, so that rows of the
        // range match them.
        let text = if rng.random_bool(0.7) {
            table.texts.choose(rng).unwrap().clone()
        } else {
            random_text(rng, 0.7, 2)
        };
        let prefix_len = rng.random_range(0..=5);
        let mut pattern: String = text.chars().take(prefix_len).collect();
        if rng.random_bool(0.85) {
            let wildcards = if glob { GLOB_WILDCARDS } else { LIKE_WILDCARDS };
            pattern.push_str(wildcards.choose(rng).unwrap());
            // The wildcard stands for one character in the middle of the text.
            if rng.random_bool(0.5) {
                pattern.extend(text.chars().skip(prefix_len + 1));
            }
        }
        if rng.random_bool(0.2) {
            pattern.push_str(&random_text(rng, 0.0, 2));
        }
        let op = if glob { "GLOB" } else { "LIKE" };
        let term = format!("a {op} '{}'", pattern.replace('\'', "''"));
        if glob || rng.random_bool(0.8) {
            return term;
        }
        // `%`, `_` and a non-ASCII escape character give no range.
        let escape = ["!", "\\", "a", "~", "%", "_", "é"].choose(rng).unwrap();
        format!("{term} ESCAPE '{escape}'")
    }

    /// A SQL literal for the pattern column: `text`, a BLOB with its bytes, the
    /// text with a NUL, NULL or a number.
    fn random_value(rng: &mut ChaCha8Rng, text: &str) -> String {
        let hex = hex(text);
        match rng.random_range(0..100) {
            0..=49 => format!("'{}'", text.replace('\'', "''")),
            // Some BLOBs end in a NUL, 0xFF, an overlong `b`, an overlong NUL or
            // a random byte.
            50..=84 => {
                let random_byte = format!("{:02x}", rng.random::<u8>());
                let end = ["", "", "", "", "", "00", "ff", "c1a2", "c080", &random_byte];
                format!("x'{hex}{}'", end.choose(rng).unwrap())
            }
            // SQLite has no string literal for text with a NUL.
            85..=89 => format!("CAST(x'{hex}0062' AS TEXT)"),
            90..=94 => "NULL".to_string(),
            // A column with TEXT affinity stores a number as text.
            _ => NUMBERS.choose(rng).unwrap().0.to_string(),
        }
    }

    /// Random text over `ALPHABET`. With probability `ab` it starts with a case
    /// variant of `ab`, so that the values and the patterns share prefixes.
    fn random_text(rng: &mut ChaCha8Rng, ab: f64, max_len: usize) -> String {
        let mut text = String::new();
        if rng.random_bool(ab) {
            text.push_str(["ab", "aB", "Ab", "AB"].choose(rng).unwrap());
        }
        for _ in 0..rng.random_range(0..=max_len) {
            text.push(*ALPHABET.choose(rng).unwrap());
        }
        text
    }

    /// In a loop over a prefix range, the terms run in the written order, as in
    /// a scan of the table. A term that fails on some rows, such as abs() of the
    /// smallest integer, shows the order: the statement fails only if the term
    /// runs on such a row before a term that is false on it. Each statement must
    /// read the range. The oracle is SQLite with a scan that reads only the keys
    /// of the range and runs the terms in the written order. Turso and the oracle
    /// must give the same rows, or both an error.
    ///
    /// The statements have no LIMIT, because the range and the scan read the
    /// rows in different orders, no subquery, which runs after the other terms,
    /// and no two terms `x = ..`, for the reason that
    /// `random_written_order_statement` gives.
    #[turso_macros::test(mvcc)]
    fn like_prefix_written_order_fuzz(db: TempDatabase) {
        let (mut rng, seed) = helpers::init_fuzz_test("like_prefix_written_order_fuzz");
        let builder = helpers::builder_from_db(&db);
        let mut counts: BTreeMap<&str, usize> = BTreeMap::new();

        let rounds = helpers::fuzz_iterations(WRITTEN_ORDER_ROUNDS);
        for round in 0..rounds {
            helpers::log_progress("like_prefix_written_order_fuzz", round, rounds, 10);
            let limbo_db = builder.clone().build();
            let limbo_conn = limbo_db.connect_limbo();
            let sqlite_conn = rusqlite::Connection::open_in_memory().unwrap();
            let table = create_written_order_table(&mut rng, &limbo_conn, &sqlite_conn);

            for _ in 0..WRITTEN_ORDER_STATEMENTS {
                let glob = rng.random_bool(0.5);
                let (index, column) = if glob { ("t_a", "a") } else { ("t_b", "b") };
                let statement = random_written_order_statement(&mut rng, &table, glob);
                let sql = &statement.sql;
                let eqp = format!("EXPLAIN QUERY PLAN {sql}");
                let plan = format!("{:?}", limbo_exec_rows(&limbo_conn, &eqp));
                let oracle = &statement.written_order;
                let context = format!(
                    "seed: {seed}\n{}\n{sql}\n{plan}\noracle: {oracle}",
                    table.ddl
                );
                *counts.entry("statements").or_default() += 1;
                assert!(
                    plan.contains(&format!("INDEX {index} ({column}>=? AND {column}<?)")),
                    "Turso reads no prefix range\n{context}"
                );

                let turso = limbo_exec_rows_fallible(&limbo_db, &limbo_conn, sql).map(sorted);
                let expected =
                    helpers::sqlite_query_rows_fallible(&sqlite_conn, oracle).map(sorted);
                helpers::assert_outcome_parity(&expected, &turso, sql, &context);
                if let (Ok(turso), Ok(expected)) = (&turso, &expected) {
                    assert_eq!(
                        turso, expected,
                        "Turso and the oracle give different rows\n{context}"
                    );
                }
                // After assert_outcome_parity, the oracle fails too. Of the terms, only abs()
                // can fail, and only with an integer overflow.
                if let Err(error) = &turso {
                    assert!(
                        error.to_string().contains("integer overflow"),
                        "Turso fails with an error that the terms do not give: {error}\n{context}"
                    );
                }
                // The class of the statement needs the outcome of a scan of the
                // table. The oracle runs the terms of that scan on a part of its
                // rows, so a statement with the outcome of the oracle fails only
                // where the scan fails.
                let scan_ok =
                    helpers::sqlite_query_rows_fallible(&sqlite_conn, &statement.scan).is_ok();
                let class = match (turso.is_ok(), scan_ok) {
                    (true, true) => "range, rows",
                    (true, false) => "range, rows where the scan of the table fails",
                    (false, _) => "range, error",
                };
                *counts.entry(class).or_default() += 1;
            }
        }

        println!("like_prefix_written_order_fuzz: {counts:?}");
        // Without this, the test passes when no statement reads a range, or
        // when no term fails. In 100 runs at the size of CI (FUZZ_MULTIPLIER
        // 0.5, 8 rounds), each of these classes had 60 or more statements.
        for class in [
            "range, rows",
            "range, error",
            "range, rows where the scan of the table fails",
        ] {
            assert!(
                counts.get(class).is_some_and(|count| *count > 0),
                "no statement in the class {class:?}\nseed: {seed}\n{counts:?}"
            );
        }
    }

    /// Creates the table `t` with the same rows and indexes in the two engines.
    /// The index on `a` is in BINARY order for GLOB, and the index on `b` in
    /// NOCASE order for LIKE. Neither index holds `n` or `x`. Some rows have
    /// the smallest integer in `n`, and one row can have it as its rowid.
    fn create_written_order_table(
        rng: &mut ChaCha8Rng,
        limbo_conn: &Arc<turso_core::Connection>,
        sqlite_conn: &rusqlite::Connection,
    ) -> WrittenOrderTable {
        let mut ids = BTreeSet::new();
        if rng.random_bool(0.75) {
            ids.insert(i64::MIN);
        }
        let row_count = rng.random_range(5..=25);
        while ids.len() < row_count {
            ids.insert(rng.random_range(-3..=40));
        }
        let mut ns = Vec::new();
        let mut rows = Vec::new();
        for id in &ids {
            let n = match rng.random_range(0..10) {
                0..=1 => Some(i64::MIN),
                2 => None,
                _ => Some(rng.random_range(-3..=5)),
            };
            ns.extend(n);
            let n = n.map_or("NULL".to_string(), |n| n.to_string());
            let [a, b] = [(); 2].map(|_| random_key(rng));
            let x = rng.random_range(0..=3);
            rows.push(format!("({id}, {a}, {b}, {n}, {x})"));
        }
        let ddl = [
            "CREATE TABLE t(id INTEGER PRIMARY KEY, a TEXT, b TEXT COLLATE NOCASE, n INT, x INT)"
                .to_string(),
            "CREATE INDEX t_a ON t(a)".to_string(),
            "CREATE INDEX t_b ON t(b)".to_string(),
            format!("INSERT INTO t VALUES {}", rows.join(", ")),
        ];
        for sql in &ddl {
            helpers::execute_on_both(limbo_conn, sqlite_conn, sql, "");
        }
        WrittenOrderTable {
            ids: ids.into_iter().collect(),
            ns,
            ddl: ddl.join(";\n"),
        }
    }

    /// A key of `WRITTEN_ORDER_KEYS` as text or as a BLOB, or NULL.
    fn random_key(rng: &mut ChaCha8Rng) -> String {
        let key = WRITTEN_ORDER_KEYS.choose(rng).unwrap();
        match rng.random_range(0..10) {
            0..=6 => format!("'{key}'"),
            7..=8 => format!("x'{}'", hex(key)),
            _ => "NULL".to_string(),
        }
    }

    /// A statement `SELECT .. FROM t WHERE ..` with a pattern term that gives a
    /// prefix range and one to three other terms, in a random order, and the
    /// two oracles of `like_prefix_written_order_fuzz`.
    fn random_written_order_statement(
        rng: &mut ChaCha8Rng,
        table: &WrittenOrderTable,
        glob: bool,
    ) -> WrittenOrderStatement {
        let (column, other, operator, any) = if glob {
            ("a", "b", "GLOB", "*")
        } else {
            ("b", "a", "LIKE", "%")
        };
        let prefix = *["a", "ab", "abc", "abX", "AB", "ab-"].choose(rng).unwrap();
        // Each rest is empty or starts with a wildcard, so the range is the
        // range of `prefix`.
        let rest = if glob {
            ["*", "*", "?d*", "*d", "[cX]*", "?", "", "?*"]
        } else {
            ["%", "%", "_d%", "%d", "_", "", "_%", "%5"]
        };
        let pattern = format!("{prefix}{}", rest.choose(rng).unwrap());
        let mut terms = vec![format!("{column} {operator} '{pattern}'")];
        // Each kind of term comes at most one time. Of two terms `x = ..`,
        // SQLite changes one into a constant that runs before the loop
        // (constant propagation), so x is then tested at the place of the other
        // term. Turso does not do this, also in a scan without an index.
        // About half of the kinds can fail and the others are false on some
        // rows, so a statement often has a term of each group, in a random
        // order.
        let count = rng.random_range(1..=3);
        for kind in rand::seq::index::sample(rng, TERM_KINDS, count) {
            terms.push(term_that_can_fail(rng, table, kind, column, other));
        }
        terms.shuffle(rng);
        let terms = terms.join(" AND ");
        let row = ["id", "id, x"].choose(rng).unwrap();

        // The keys of a range in BINARY order are the keys that GLOB matches
        // with the prefix and `*`. In a range in NOCASE order, the text keys are
        // the keys that LIKE matches with the prefix and `%`, and the BLOB keys
        // are between the bytes of the prefix in upper case and the bytes after
        // the prefix in lower case. For the prefixes above, this holds the keys
        // that the range reads and no other key.
        let range = if glob {
            format!("{column} GLOB '{prefix}{any}'")
        } else {
            let mut end = prefix.to_ascii_lowercase().into_bytes();
            *end.last_mut().unwrap() += 1;
            format!(
                "(typeof({column}) = 'text' AND {column} LIKE '{prefix}{any}' \
                 OR typeof({column}) = 'blob' AND {column} >= x'{}' AND {column} < x'{}')",
                hex(&prefix.to_ascii_uppercase()),
                hex(std::str::from_utf8(&end).unwrap())
            )
        };
        WrittenOrderStatement {
            sql: format!("SELECT {row} FROM t WHERE {terms}"),
            written_order: format!("SELECT {row} FROM t NOT INDEXED WHERE {range} AND {terms}"),
            scan: format!("SELECT {row} FROM t NOT INDEXED WHERE {terms}"),
        }
    }

    /// A term of a kind from 0 to 6, which fails on some rows, or of a kind from
    /// 7 to 12, which is false on some rows.
    fn term_that_can_fail(
        rng: &mut ChaCha8Rng,
        table: &WrittenOrderTable,
        kind: usize,
        column: &str,
        other: &str,
    ) -> String {
        match kind {
            0 => "abs(id) > 0".to_string(),
            1 => format!(
                "abs(id - 9223372036854775807 - {}) >= 0",
                fails_after(rng, &table.ids)
            ),
            2 => format!("abs(CAST(substr({column}, 3) AS INTEGER)) >= 0"),
            3 => "abs(n) > 0".to_string(),
            4 => format!(
                "abs(n - 9223372036854775807 - {}) >= 0",
                fails_after(rng, &table.ns)
            ),
            5 => format!("abs(CAST(substr({other}, 3) AS INTEGER)) >= 0"),
            6 => "abs(n + id) >= 0".to_string(),
            7 => "id % 2 = 0".to_string(),
            8 => format!("length({column}) > 3"),
            9 => format!("{column} <> 'abcd'"),
            10 => "n > 0".to_string(),
            11 => format!("x = {}", rng.random_range(0..=3)),
            12 => "n IS NOT NULL".to_string(),
            _ => unreachable!("there are {TERM_KINDS} kinds of terms"),
        }
    }

    /// A `c` for which `abs(v - 9223372036854775807 - c)` fails on one of
    /// `values`: `v - 9223372036854775807 - c` is the smallest integer for
    /// `v = c - 1`. For a `v` below -1 the first subtraction gives a REAL.
    fn fails_after(rng: &mut ChaCha8Rng, values: &[i64]) -> i64 {
        let targets: Vec<i64> = values.iter().copied().filter(|v| *v >= -1).collect();
        targets.choose(rng).map_or(0, |v| v + 1)
    }

    fn hex(text: &str) -> String {
        text.bytes().map(|byte| format!("{byte:02x}")).collect()
    }

    /// The rows in one order, so that two results with the same rows, each row the
    /// same number of times, are equal.
    fn sorted(mut rows: Vec<Vec<Value>>) -> Vec<Vec<Value>> {
        rows.sort_by_cached_key(|row| format!("{row:?}"));
        rows
    }
}
