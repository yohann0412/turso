//! The plans of LIKE and GLOB terms with a literal prefix, and the rows where they depend on the
//! plan. The rows for each form of a pattern are in `like-glob-prefix-index-range.sqltest`.

use crate::assertions::{AssertProgram, AssertQueryPlan};
use crate::common::{limbo_exec_rows, limbo_exec_rows_fallible, sqlite_exec_rows, TempDatabase};
use asserting::prelude::*;
use rusqlite::types::Value;
use std::sync::Arc;

/// Most tables get the rows of `src`. A range that a test reads has text keys, BLOB keys (the
/// bytes of a text key, a case variant, a longer key, a key with 0xFF), keys that the pattern
/// does not match, and keys outside. No two text keys are equal under NOCASE, so each ORDER BY
/// on a key column has one result.
///
/// `k` is the first key column of the tables with more key columns, the second key column of `m`
/// and `m_desc`, which have each key two times, a column with no index in `g_asc` and `l_asc`,
/// and the `u.id` of a correlated subquery: `k = 1` has text and BLOB matches
/// for `abc`, the only match of `k = 2` is a BLOB, and `k = 3` has no match. The rows from 80 on
/// match the patterns with a quote, an `@`, a `Z` or an escaped `_`.
const SCHEMA: &str = "
CREATE TABLE src(id INTEGER PRIMARY KEY, k INT, v);
INSERT INTO src VALUES
 (1, 1, 'ab'), (2, 1, 'abc'), (3, 1, 'abcd'), (4, 1, 'abce'), (5, 1, 'ABCF'), (6, 1, 'aBcG'),
 (7, 1, 'abXd'), (8, 1, 'abxc'), (9, 1, 'abd'), (10, 1, 'ac'),
 (30, 1, x'616263'), (31, 1, x'414243'), (32, 1, x'41624364'), (33, 1, x'61626364'),
 (34, 1, x'616263FF'), (35, 1, x'6162FF'), (36, 1, x'61625864'), (37, 1, x'6162'),
 (38, 1, x'616264'), (39, 1, NULL),
 (50, 2, x'6162637A'), (51, 2, 'abb'), (52, 2, x'6163'), (60, 3, 'abbc'), (61, 3, x'6164'),
 (70, NULL, 'abcn'), (80, 3, 'ab@x'), (81, 3, x'6162405A'), (82, 3, 'abZz'), (83, 3, 'abzy'),
 (84, 3, 'it''s on'), (85, 3, 'ab_d'), (86, 3, x'61625F6478');
CREATE TABLE g_asc(id INTEGER PRIMARY KEY, a TEXT, n INT, k INT);
CREATE INDEX g_asc_a ON g_asc(a); INSERT INTO g_asc SELECT id, v, id, k FROM src;
CREATE TABLE g_desc(id INTEGER PRIMARY KEY, a TEXT, n INT);
CREATE INDEX g_desc_a ON g_desc(a DESC); INSERT INTO g_desc SELECT id, v, id FROM src;
CREATE TABLE l_asc(id INTEGER PRIMARY KEY, b TEXT COLLATE NOCASE, n INT, k INT);
CREATE INDEX l_asc_b ON l_asc(b); INSERT INTO l_asc SELECT id, v, id, k FROM src;
CREATE TABLE l_desc(id INTEGER PRIMARY KEY, b TEXT COLLATE NOCASE, n INT);
CREATE INDEX l_desc_b ON l_desc(b DESC); INSERT INTO l_desc SELECT id, v, id FROM src;
CREATE TABLE m(id INTEGER PRIMARY KEY, a TEXT, k INT);
CREATE INDEX m_ak ON m(a, k); INSERT INTO m SELECT id, v, k FROM src;
INSERT INTO m SELECT id + 100, v, id FROM src;
CREATE TABLE m_desc(id INTEGER PRIMARY KEY, a TEXT, k INT);
CREATE INDEX m_desc_ak ON m_desc(a DESC, k DESC); INSERT INTO m_desc SELECT * FROM m;
CREATE TABLE e_nocase(id INTEGER PRIMARY KEY, e TEXT);
CREATE INDEX e_nocase_e ON e_nocase(e COLLATE NOCASE); INSERT INTO e_nocase SELECT id, v FROM src;
CREATE TABLE k_e(id INTEGER PRIMARY KEY, k INT, e TEXT, n INT);
CREATE INDEX k_e_ke ON k_e(k, e); INSERT INTO k_e SELECT id, k, v, id FROM src;
CREATE TABLE k_e_desc(id INTEGER PRIMARY KEY, k INT, e TEXT);
CREATE INDEX k_e_desc_ke ON k_e_desc(k, e DESC); INSERT INTO k_e_desc SELECT id, k, v FROM src;
CREATE TABLE k_l(id INTEGER PRIMARY KEY, k INT, l TEXT COLLATE NOCASE);
CREATE INDEX k_l_kl ON k_l(k, l); INSERT INTO k_l SELECT id, k, v FROM src;
CREATE TABLE k_j_a(id INTEGER PRIMARY KEY, k INT, j INT, a TEXT);
CREATE INDEX k_j_a_kja ON k_j_a(k, j DESC, a DESC);
INSERT INTO k_j_a SELECT id, k, nullif(id % 3, 1), v FROM src;
CREATE TABLE k_twice(id INTEGER PRIMARY KEY, k INT, e TEXT, n INT);
CREATE INDEX k_twice_k ON k_twice(k); CREATE INDEX k_twice_ke ON k_twice(k, e);
INSERT INTO k_twice SELECT id, k, v, id FROM src;
CREATE TABLE a_n(id INTEGER PRIMARY KEY, a TEXT, n INT);
CREATE INDEX a_n_a ON a_n(a); CREATE INDEX a_n_n ON a_n(n);
INSERT INTO a_n SELECT id, v, id % 7 FROM src;
CREATE TABLE y_f(id INTEGER PRIMARY KEY, y INT, f TEXT, pad TEXT);
CREATE INDEX y_f_yf ON y_f(y, f); CREATE INDEX y_f_f ON y_f(f);
INSERT INTO y_f SELECT id, id % 5, v, 'pad' FROM src;
CREATE TABLE two(id INTEGER PRIMARY KEY, a TEXT);
CREATE INDEX two_bin ON two(a); CREATE INDEX two_nocase ON two(a COLLATE NOCASE);
INSERT INTO two SELECT id, v FROM src;
CREATE TABLE aff(id INTEGER PRIMARY KEY, i INT, u, r TEXT COLLATE RTRIM, t TEXT, c VARCHAR(10));
CREATE INDEX aff_i ON aff(i); CREATE INDEX aff_u ON aff(u); CREATE INDEX aff_r ON aff(r);
CREATE INDEX aff_t ON aff(t); CREATE INDEX aff_c ON aff(c);
INSERT INTO aff SELECT id, v, v, v, v, v FROM src;
CREATE TABLE strict_t(id INTEGER PRIMARY KEY, a TEXT) STRICT; CREATE INDEX strict_t_a ON strict_t(a);
INSERT INTO strict_t SELECT id, v FROM src WHERE typeof(v) = 'text';
CREATE TABLE auto_pk(a TEXT PRIMARY KEY, id INT); INSERT INTO auto_pk SELECT v, id FROM src;
CREATE TABLE gen(id INTEGER PRIMARY KEY, a TEXT, v TEXT GENERATED ALWAYS AS (a || '') VIRTUAL);
CREATE INDEX gen_v ON gen(v);
CREATE TABLE gen_stored(id INTEGER PRIMARY KEY, a TEXT, v TEXT GENERATED ALWAYS AS (a) STORED);
CREATE INDEX gen_stored_v ON gen_stored(v); INSERT INTO gen_stored(id, a) SELECT id, v FROM src;
CREATE TABLE expr_key(id INTEGER PRIMARY KEY, a TEXT); CREATE INDEX expr_key_a ON expr_key(lower(a));
CREATE TABLE p_term(id INTEGER PRIMARY KEY, a TEXT);
CREATE INDEX p_term_a ON p_term(a) WHERE a GLOB 'abc*'; INSERT INTO p_term SELECT id, v FROM src;
CREATE TABLE p_other(id INTEGER PRIMARY KEY, a TEXT, n INT);
CREATE INDEX p_other_a ON p_other(a) WHERE n > 3; INSERT INTO p_other SELECT id, v, id FROM src;
CREATE TABLE u(id INTEGER PRIMARY KEY, y INT); INSERT INTO u VALUES (1, 0), (2, 1), (3, 2);
CREATE VIEW v_abc AS SELECT id FROM g_asc WHERE a GLOB 'abc*';
CREATE VIEW v_all AS SELECT id, a FROM g_asc;
CREATE TABLE inf(id INTEGER PRIMARY KEY, i INT); CREATE INDEX inf_i ON inf(i);
INSERT INTO inf VALUES (1, 9e999), (2, 'Ix'), (3, -9e999), (4, 7);
CREATE TABLE not_ascii(id INTEGER PRIMARY KEY, t TEXT COLLATE NOCASE);
CREATE INDEX not_ascii_t ON not_ascii(t);
INSERT INTO not_ascii VALUES (1, x'A978'), (2, '©y'), (3, x'C2A978'), (4, 'abc'), (5, x'AA78');
";

/// A copy of the setups `rows`, `duplicates` and `row_order` of
/// `like-glob-prefix-index-range.sqltest`, with the same tables, indexes and rows. The tests that
/// use it check the plans of the cases of that file, and the file checks the rows.
const SQLTEST_SCHEMA: &str = "
CREATE TABLE g_asc(id INTEGER PRIMARY KEY, a TEXT, n INT);
CREATE TABLE l_asc(id INTEGER PRIMARY KEY, b TEXT COLLATE NOCASE);
INSERT INTO g_asc(id, a) VALUES
 (1, 'abc'), (2, 'abcd'), (3, 'abcde'), (4, 'ABCz'), (5, 'aBcq'), (6, 'abd'),
 (7, 'ab'), (8, 'ac'), (9, 'abXd'), (10, 'abXe'), (11, 'ab_d'), (12, 'ab@x'),
 (13, 'ab['), (14, 'abA'), (15, 'abZq'), (16, 'abz'), (17, 'it''s ok'),
 (18, 'IT''S'), (19, 'it''t'), (20, 'a%bc'), (21, 'aXbc'), (22, 'zbc'), (23, ''),
 (24, NULL), (25, x'616263'), (26, x'61626364'), (27, x'41426344'),
 (28, x'6162636465'), (29, x'616263FF'), (30, x'6162'), (31, x'61625F64'),
 (32, x'6162407A'), (33, x'61625A'), (34, x'41425A31'), (35, x'4163'),
 (36, x'69742773206F6B'), (37, x'61256243'), (38, x'FF'), (39, x'');
INSERT INTO l_asc SELECT id, a FROM g_asc;
INSERT INTO g_asc(id, a, n) VALUES
 (40, 'abcdf', 5), (41, 'zbc', 5), (42, NULL, 5), (43, 'abcg', 7), (44, 'zz', 1),
 (45, NULL, 10), (46, NULL, 15), (47, NULL, 100), (48, NULL, 21), (49, NULL, -1),
 (50, NULL, 'abc');
CREATE INDEX g_asc_a ON g_asc(a);
CREATE INDEX g_asc_n ON g_asc(n);
CREATE INDEX l_asc_b ON l_asc(b);
CREATE TABLE g_desc(id INTEGER PRIMARY KEY, a TEXT, n INT);
INSERT INTO g_desc SELECT * FROM g_asc;
CREATE INDEX g_desc_a ON g_desc(a DESC);
CREATE TABLE l_desc(id INTEGER PRIMARY KEY, b TEXT COLLATE NOCASE);
INSERT INTO l_desc SELECT * FROM l_asc;
CREATE INDEX l_desc_b ON l_desc(b DESC);
CREATE TABLE dup_asc(id INTEGER PRIMARY KEY, a TEXT);
CREATE TABLE dup_desc(id INTEGER PRIMARY KEY, a TEXT);
CREATE INDEX dup_asc_a ON dup_asc(a);
CREATE INDEX dup_desc_a ON dup_desc(a DESC);
INSERT INTO dup_asc VALUES
 (1, 'abc'), (2, x'616263'), (3, 'abcd'), (4, x'61626364'), (5, 'abc'),
 (6, x'616263'), (7, 'abcd'), (8, 'abce'), (9, x'6162637A'), (10, 'ab'),
 (11, x'616264');
INSERT INTO dup_desc SELECT * FROM dup_asc;
CREATE TABLE s(id INTEGER PRIMARY KEY, a TEXT, n INT);
CREATE INDEX s_a ON s(a);
INSERT INTO s VALUES (1, 'abc', 9223372036854775807), (2, 'abz', -1), (3, 'abd', 1);
";

// The plan step of the prefix range of each table, from the index name on. The whole step is
// `SEARCH <table> USING [COVERING] INDEX <index> (<key>)`.
const G_ASC: &str = "g_asc_a (a>=? AND a<?)";
const G_DESC: &str = "g_desc_a (a>=? AND a<?)";
const L_ASC: &str = "l_asc_b (b>=? AND b<?)";
const L_DESC: &str = "l_desc_b (b>=? AND b<?)";
const E_NOCASE: &str = "e_nocase_e (e>=? AND e<?)";

/// The tables of `SCHEMA`, or of another schema, in Turso and in SQLite.
struct Engines {
    tmp_db: TempDatabase,
    turso: Arc<turso_core::Connection>,
    sqlite: rusqlite::Connection,
}

#[test]
fn literal_prefix_reads_an_index_range() {
    let db = engines();
    for (table, term, step) in [
        // Each term reads the index that is in the order of its range.
        ("two", "a GLOB 'abc*'", "two_bin (a>=? AND a<?)"),
        ("two", "a LIKE 'abc%'", "two_nocase (a>=? AND a<?)"),
        ("l_asc", "b LIKE 'a\\bc%' ESCAPE '\\'", L_ASC),
        // The parentheses are around the whole term, not around an operand.
        ("aff", "(t GLOB 'abc*')", "aff_t (t>=? AND t<?)"),
        // Each column with TEXT affinity has the range.
        ("aff", "c GLOB 'abc*'", "aff_c (c>=? AND c<?)"),
        ("strict_t", "a GLOB 'abc*'", "strict_t_a (a>=? AND a<?)"),
        (
            "auto_pk",
            "a GLOB 'abc*'",
            "sqlite_autoindex_auto_pk_1 (a>=? AND a<?)",
        ),
        // A STORED generated column is in the row, so it is a key column as the other columns
        // are. The VIRTUAL column of `gen` is not.
        ("gen_stored", "v GLOB 'abc*'", "gen_stored_v (v>=? AND v<?)"),
        // A name in double quotes that is no column is a string literal. The sqlite3 shell
        // refuses such a string, but the SQLite build of the tests accepts it.
        ("g_asc", "a GLOB \"abc*\"", G_ASC),
        // The `<>` on the column of the range is a filter and makes no bound.
        ("g_asc", "a GLOB 'abc*' AND a <> 'abcd'", G_ASC),
        // The NOCASE index cannot serve a comparison in BINARY order, so it is a filter too.
        ("l_asc", "b LIKE 'abc%' AND b > 'a' COLLATE BINARY", L_ASC),
        // Without INDEXED BY, `n = 3` makes a key in `a_n_n`.
        (
            "a_n INDEXED BY a_n_a",
            "a GLOB 'abc*' AND n = 3",
            "a_n_a (a>=? AND a<?)",
        ),
    ] {
        assert_step_and_rows(&db, &format!("SELECT id FROM {table} WHERE {term}"), step);
    }
    // The patterns of the row matrices of `like-glob-prefix-index-range.sqltest`, on the ASC and
    // the DESC table of each matrix.
    let glob = [("g_asc", G_ASC), ("g_desc", G_DESC)];
    let like = [("l_asc", L_ASC), ("l_desc", L_DESC)];
    for (tables, term) in [
        (glob, "a GLOB 'abcd'"),
        (like, "b LIKE 'abcd'"),
        (glob, "a GLOB 'ab?d*'"),
        (glob, "a GLOB 'ab[cX]*'"),
        (glob, "a GLOB 'ab@*'"),
        (like, "b LIKE 'ab@%'"),
        (glob, "a GLOB 'abZ*'"),
        (like, "b LIKE 'abZ%'"),
        (glob, "a GLOB 'it''s*'"),
        (like, "b LIKE 'it''s%'"),
        (like, "b LIKE 'abq_d%' ESCAPE 'q'"),
        (like, "b LIKE 'a\\%b%' ESCAPE '\\'"),
    ] {
        for (table, step) in tables {
            assert_step_and_rows(&db, &format!("SELECT id FROM {table} WHERE {term}"), step);
        }
    }
    // The index does not have `n`, so each pass reads the table row.
    assert_step_and_rows(&db, "SELECT id, n FROM g_asc WHERE a GLOB 'abc*'", G_ASC);
}

/// The cases of `like-glob-prefix-index-range.sqltest` with a wildcard after the prefix read the
/// range of the prefix.
#[test]
fn wildcard_after_the_prefix_reads_the_range_of_the_prefix() {
    let db = engines_with(SQLTEST_SCHEMA);
    for (sql, step) in [
        (
            "SELECT id FROM g_asc WHERE a GLOB 'ab?[cd]*'",
            "SEARCH g_asc USING COVERING INDEX g_asc_a (a>=? AND a<?)",
        ),
        (
            "SELECT id FROM l_asc WHERE b LIKE 'ab_d%'",
            "SEARCH l_asc USING COVERING INDEX l_asc_b (b>=? AND b<?)",
        ),
    ] {
        assert_that!(plan(&db, sql))
            .named(sql)
            .has_step_containing(step);
    }
}

/// A BINARY and a NOCASE index on one column of a table with more columns. Each index holds each
/// column of the query, so the plan without the pattern scans the index that was created last.
/// The range takes the place of that scan only on the same index.
#[test]
fn index_pair_reads_the_range_of_the_index_created_last() {
    let db = engines();
    execute_batch(
        &db,
        "CREATE TABLE pair_bn(id INTEGER PRIMARY KEY, a TEXT, n INT);
         CREATE INDEX pair_bn_bin ON pair_bn(a);
         CREATE INDEX pair_bn_nocase ON pair_bn(a COLLATE NOCASE);
         INSERT INTO pair_bn SELECT id, v, id FROM src;
         CREATE TABLE pair_nb(id INTEGER PRIMARY KEY, a TEXT, n INT);
         CREATE INDEX pair_nb_nocase ON pair_nb(a COLLATE NOCASE);
         CREATE INDEX pair_nb_bin ON pair_nb(a);
         INSERT INTO pair_nb SELECT id, v, id FROM src;",
    );
    for (table, term, step) in [
        ("pair_bn", "a LIKE 'abc%'", "pair_bn_nocase (a>=? AND a<?)"),
        ("pair_nb", "a GLOB 'abc*'", "pair_nb_bin (a>=? AND a<?)"),
        // FIXME: The pattern that needs the other index gets no range. SQLite reads the range
        // on the other index.
        (
            "pair_bn",
            "a GLOB 'abc*'",
            "SCAN pair_bn USING COVERING INDEX pair_bn_nocase",
        ),
        (
            "pair_nb",
            "a LIKE 'abc%'",
            "SCAN pair_nb USING COVERING INDEX pair_nb_bin",
        ),
    ] {
        assert_step_and_rows(&db, &format!("SELECT id FROM {table} WHERE {term}"), step);
    }
}

/// An index on `(a, b)` and an index on `(b, a)` of a table with more columns. As in
/// `index_pair_reads_the_range_of_the_index_created_last`, the plan without the pattern scans the
/// index that was created last, and only that index can get the range. It gets the range only
/// when it starts with `a`.
#[test]
fn two_column_index_pair_reads_the_range_of_the_index_created_last() {
    let db = engines();
    execute_batch(
        &db,
        "CREATE TABLE ab_then_ba(id INTEGER PRIMARY KEY, a TEXT, b INT, n INT);
         CREATE INDEX ab_then_ba_ab ON ab_then_ba(a, b);
         CREATE INDEX ab_then_ba_ba ON ab_then_ba(b, a);
         INSERT INTO ab_then_ba SELECT id, v, k, id FROM src;
         CREATE TABLE ba_then_ab(id INTEGER PRIMARY KEY, a TEXT, b INT, n INT);
         CREATE INDEX ba_then_ab_ba ON ba_then_ab(b, a);
         CREATE INDEX ba_then_ab_ab ON ba_then_ab(a, b);
         INSERT INTO ba_then_ab SELECT id, v, k, id FROM src;",
    );
    for (table, step) in [
        // FIXME: The index that was created last does not start with `a`, so the pattern gets no
        // range. SQLite reads the range on `ab_then_ba_ab`.
        (
            "ab_then_ba",
            "SCAN ab_then_ba USING COVERING INDEX ab_then_ba_ba",
        ),
        (
            "ba_then_ab",
            "SEARCH ba_then_ab USING COVERING INDEX ba_then_ab_ab (a>=? AND a<?)",
        ),
    ] {
        assert_step_and_rows(
            &db,
            &format!("SELECT a, b FROM {table} WHERE a GLOB 'abc*'"),
            step,
        );
    }
}

/// Two BINARY indexes start with `f`, and the statement needs the order of the longer one. The
/// plan without the pattern scans the longer index for its order. The `SELECT *` case of
/// `f_then_fy` pins a limit: when neither index holds each column of the query and the shorter
/// index was created first, the plan keeps that scan.
#[test]
fn order_of_the_longer_of_two_indexes_depends_on_creation_order() {
    let db = engines();
    execute_batch(
        &db,
        "CREATE TABLE f_then_fy(id INTEGER PRIMARY KEY, f TEXT, y, b);
         CREATE INDEX f_then_fy_f ON f_then_fy(f); CREATE INDEX f_then_fy_fy ON f_then_fy(f, y);
         INSERT INTO f_then_fy SELECT id, v, k, id FROM src;
         CREATE TABLE fy_then_f(id INTEGER PRIMARY KEY, f TEXT, y, b);
         CREATE INDEX fy_then_f_fy ON fy_then_f(f, y); CREATE INDEX fy_then_f_f ON fy_then_f(f);
         INSERT INTO fy_then_f SELECT id, v, k, id FROM src;",
    );
    for (columns, table, step) in [
        (
            "*",
            "fy_then_f",
            "SEARCH fy_then_f USING INDEX fy_then_f_fy (f>=? AND f<?)",
        ),
        // The longer index holds each column of this query.
        (
            "f, y",
            "f_then_fy",
            "SEARCH f_then_fy USING COVERING INDEX f_then_fy_fy (f>=? AND f<?)",
        ),
        // FIXME: The second search compares both ranges. Main's choice between two candidates
        // counts the order only for a candidate that it tries after the other, and it tries the
        // newest index first, so the range of `f_then_fy_f` wins without the order, and the scan
        // stays. Main gives a hand-written range on `f` and a sort in the same case. SQLite reads
        // the range of `f_then_fy_fy`.
        ("*", "f_then_fy", "SCAN f_then_fy USING INDEX f_then_fy_fy"),
    ] {
        let sql = format!("SELECT {columns} FROM {table} WHERE f GLOB 'abc*' ORDER BY f, y");
        assert_that!(plan(&db, &sql))
            .named(&sql)
            .has_step_containing(step)
            .has_no_step_containing("ORDER BY");
        assert_ordered_rows(&db, &sql);
    }
}

/// Each run of the loop seeks one time and reads only the keys of its range. The term stays a
/// filter, so a bound that lets a run read more keys gives the same rows and the same plan.
/// `ranges` is the text range and the BLOB range of the term, and SQLite counts their keys.
/// `index_steps` counts each step that lands on a key, and the last step of a run lands on the
/// key after the run. In `SCHEMA` a key follows each run in the order of the read, so the steps
/// are equal to the keys.
#[test]
fn range_reads_only_the_keys_of_its_two_runs() {
    let db = engines();
    let glob = "a >= 'abc' AND a < 'abd' OR a >= x'616263' AND a < x'616264'";
    let like = "b >= 'ABC' AND b < 'abd' OR b >= x'414243' AND b < x'616264'";
    for (table, term, order, ranges) in [
        ("g_asc", "a GLOB 'abc*'", "", glob),
        ("g_asc", "a GLOB 'abc*'", "ORDER BY a DESC", glob),
        ("g_desc", "a GLOB 'abc*'", "", glob),
        ("g_desc", "a GLOB 'abc*'", "ORDER BY a", glob),
        ("l_asc", "b LIKE 'abc%'", "", like),
        ("l_desc", "b LIKE 'abc%'", "ORDER BY b", like),
    ] {
        let sql = format!("SELECT id FROM {table} WHERE {term} {order}");
        let keys = sqlite_exec_rows(
            &db.sqlite,
            &format!("SELECT count(*) FROM {table} WHERE {ranges}"),
        );
        let mut stmt = db.turso.prepare(&sql).unwrap();
        stmt.run_ignore_rows().unwrap();
        let metrics = stmt.metrics();
        assert_that!(metrics.btree_index_seeks)
            .named(&sql)
            .is_equal_to(2);
        assert_that!(keys)
            .named(&sql)
            .is_equal_to(vec![row![metrics.index_steps as i64]]);
    }
}

/// Two pattern terms on one column. A key column has one range, so of the terms that an index
/// can use, the first one makes the key and the other one is a filter. The upper bound in the
/// program shows which term makes the key. GLOB can use only a BINARY index and LIKE only a
/// NOCASE index, so on `l_asc` the second term makes the key, as in SQLite. On `two` the ranges
/// of the two terms are on different indexes, and in the two orders the plan reads `two_nocase`,
/// as SQLite does.
#[test]
fn first_pattern_term_of_an_index_makes_the_key() {
    let db = engines();
    let nocase = "two_nocase (a>=? AND a<?)";
    // FIXME: Of two pattern terms that can use the same index, SQLite takes the last one for the
    // key.
    for (table, term, step, upper_bound) in [
        ("g_asc", "a GLOB 'ab*' AND a GLOB 'abc*'", G_ASC, "='ac'"),
        ("g_asc", "a GLOB 'abc*' AND a GLOB 'ab*'", G_ASC, "='abd'"),
        ("l_asc", "b GLOB 'ab*' AND b LIKE 'abc%'", L_ASC, "='abd'"),
        ("two", "a GLOB 'abc*' AND a LIKE 'abd%'", nocase, "='abe'"),
        ("two", "a LIKE 'abd%' AND a GLOB 'abc*'", nocase, "='abe'"),
    ] {
        let sql = format!("SELECT id FROM {table} WHERE {term}");
        assert_step_and_rows(&db, &sql, step);
        assert_that!(limbo_exec_rows(&db.turso, &format!("EXPLAIN {sql}")))
            .named(&sql)
            .has_comment_containing(upper_bound);
    }
}

/// A range has its text keys before its BLOB keys. The index gives the order of an ORDER BY
/// only when the loop reads the two kinds in the order of the read: the BLOB keys first for a
/// DESC key column or a backward read.
#[test]
fn prefix_range_keeps_the_order_of_the_index() {
    let db = engines();
    for (table, term, order, step) in [
        ("g_asc", "a GLOB 'abc*'", "a", G_ASC),
        ("g_desc", "a GLOB 'abc*'", "a", G_DESC),
        ("l_asc", "b LIKE 'abc%'", "b", L_ASC),
        ("l_desc", "b LIKE 'abc%'", "b", L_DESC),
        ("e_nocase", "e LIKE 'abc%'", "e COLLATE NOCASE", E_NOCASE),
    ] {
        for direction in ["", " DESC"] {
            for limit in ["", " LIMIT 2 OFFSET 1"] {
                let sql = format!(
                    "SELECT id FROM {table} WHERE {term} ORDER BY {order}{direction}{limit}"
                );
                assert_that!(plan(&db, &sql))
                    .named(&sql)
                    .has_step_containing(step)
                    .has_no_step_containing("ORDER BY");
                assert_ordered_rows(&db, &sql);
            }
        }
    }
    // The text run has the keys of rows 2, 3, 4 and 70, and the BLOB run the keys of rows 30, 33,
    // 34 and 50. In the order of each index, the first run of `g_asc` is the text run and the
    // first run of `g_desc` is the BLOB run. OFFSET 3 skips keys of the first run only, and the
    // two rows after them come from the two runs.
    for (table, order, step) in [("g_asc", "a", G_ASC), ("g_desc", "a DESC", G_DESC)] {
        let sql =
            format!("SELECT id FROM {table} WHERE a GLOB 'abc*' ORDER BY {order} LIMIT 2 OFFSET 3");
        assert_that!(plan(&db, &sql))
            .named(&sql)
            .has_step_containing(step)
            .has_no_step_containing("ORDER BY");
        assert_ordered_rows(&db, &sql);
    }
    // Equal keys are next to each other, so a group and a DISTINCT need no sort and no hash
    // table. Main scans the index for each of these statements, except for the DISTINCT with
    // `n > 0`: there main scans the table and uses a hash table. The rows of the statements
    // without `n > 0` and without DISTINCT are in the .sqltest file.
    for (table, step) in [("g_asc", G_ASC), ("g_desc", G_DESC)] {
        for sql in [
            format!("SELECT a, count(*) FROM {table} WHERE a GLOB 'abc*' GROUP BY a"),
            format!("SELECT min(a) FROM {table} WHERE a GLOB 'abc*'"),
            format!("SELECT max(a) FROM {table} WHERE a GLOB 'abc*'"),
        ] {
            assert_that!(plan(&db, &sql))
                .named(&sql)
                .has_step_containing(step)
                .has_no_step_containing("USE ");
        }
        for sql in [
            format!("SELECT DISTINCT a FROM {table} WHERE a GLOB 'abc*'"),
            format!("SELECT DISTINCT a FROM {table} WHERE a GLOB 'abc*' AND n > 0"),
            format!("SELECT a, count(*) FROM {table} WHERE a GLOB 'abc*' AND n > 0 GROUP BY a"),
        ] {
            assert_step_and_rows(&db, &sql, step);
            assert_that!(plan(&db, &sql))
                .named(&sql)
                .has_no_step_containing("USE ");
        }
    }
    // The range is on the first column of an index with two columns, so each run gives its keys
    // in the order of the two columns.
    for (table, step) in [
        ("m", "m_ak (a>=? AND a<?)"),
        ("m_desc", "m_desc_ak (a>=? AND a<?)"),
    ] {
        for order in ["a, k", "a DESC, k DESC"] {
            let sql = format!("SELECT id, k FROM {table} WHERE a GLOB 'abc*' ORDER BY {order}");
            assert_that!(plan(&db, &sql))
                .named(&sql)
                .has_step_containing(step)
                .has_no_step_containing("ORDER BY");
            assert_ordered_rows(&db, &sql);
        }
    }
    // The index of `e_nocase` is not in the order of the column.
    let sql = "SELECT id FROM e_nocase WHERE e LIKE 'abc%' ORDER BY e";
    assert_that!(plan(&db, sql))
        .named(sql)
        .has_step_containing(E_NOCASE)
        .has_step_containing("ORDER BY");
    assert_ordered_rows(&db, sql);
}

/// The window and GROUP BY cases of `like-glob-prefix-index-range.sqltest` get the rows in the
/// order of the range, with no sort.
#[test]
fn window_and_group_by_read_the_range_with_no_sort() {
    let db = engines_with(SQLTEST_SCHEMA);
    for table in ["g_asc", "g_desc"] {
        for order in ["a", "a DESC"] {
            let sql = format!(
                "SELECT id, row_number() OVER (ORDER BY {order}) FROM {table} WHERE a GLOB 'abc*'"
            );
            assert_that!(plan(&db, &sql))
                .named(&sql)
                .has_step_containing(&format!(
                    "SEARCH {table} USING COVERING INDEX {table}_a (a>=? AND a<?)"
                ))
                .has_no_step_containing("USE ");
        }
    }
    let sql = "SELECT typeof(a), CAST(a AS TEXT), count(*) FROM dup_desc WHERE a GLOB 'abc*' \
               GROUP BY a ORDER BY a DESC";
    assert_that!(plan(&db, sql))
        .named(sql)
        .has_step_containing("SEARCH dup_desc USING COVERING INDEX dup_desc_a (a>=? AND a<?)")
        .has_no_step_containing("USE ");
}

/// A scan in the order of another index or of the rowid stays, and the pattern reads no range.
#[test]
fn scan_in_the_order_of_another_index_stays() {
    let db = engines();
    // Without the range, the plan scans another index in the order of the statement, or the
    // table in the order of the rowid. A read in that order can stop early, also where the
    // statement has no LIMIT of its own, such as a scalar subquery or a subquery under an outer
    // LIMIT. The costs do not show this, so the scan stays. SQLite reads the range and sorts.
    const A_N_N: &str = "SCAN a_n USING INDEX a_n_n";
    for (sql, step) in [
        (
            "SELECT id FROM a_n WHERE a GLOB 'abc*' ORDER BY n LIMIT 1",
            A_N_N,
        ),
        ("SELECT min(n) FROM a_n WHERE a GLOB 'abc*'", A_N_N),
        (
            "SELECT id FROM a_n WHERE a GLOB 'abc*' ORDER BY n, id",
            A_N_N,
        ),
        (
            "SELECT n, count(*) FROM a_n WHERE a GLOB 'abc*' GROUP BY n",
            A_N_N,
        ),
        (
            "SELECT (SELECT id FROM a_n WHERE a GLOB 'abc*' ORDER BY n, id)",
            A_N_N,
        ),
        (
            "SELECT * FROM (SELECT id FROM a_n WHERE a GLOB 'abc*' ORDER BY n, id) LIMIT 2",
            A_N_N,
        ),
        (
            "SELECT id, row_number() OVER (ORDER BY n, id) FROM a_n WHERE a GLOB 'abc*' LIMIT 2",
            A_N_N,
        ),
        (
            "SELECT id FROM g_asc WHERE a GLOB 'abc*' ORDER BY id",
            "SCAN g_asc",
        ),
    ] {
        assert_that!(plan(&db, sql))
            .named(sql)
            .has_step_containing(step)
            .has_no_step_containing("USE ");
        assert_ordered_rows(&db, sql);
    }
    // A scan of an index that covers the query stays too: a range on another index reads the
    // table row of each key, and a DISTINCT reads the scan in the order of `y` and stops after
    // the LIMIT. Any 3 values of `y` are a correct result, so only the plan is checked.
    for sql in [
        "SELECT sum(y) FROM y_f WHERE f GLOB 'abc*'",
        "SELECT DISTINCT y FROM y_f WHERE f GLOB 'abc*' LIMIT 3",
    ] {
        assert_that!(plan(&db, sql))
            .named(sql)
            .has_step_containing("SCAN y_f USING COVERING INDEX y_f_yf")
            .has_no_step_containing("USE ");
    }
    assert_ordered_rows(&db, "SELECT sum(y) FROM y_f WHERE f GLOB 'abc*'");
}

/// The estimate of a prefix range is the same for each prefix, so the costs cannot show that
/// the key of a different term reads fewer rows. That key thus stays as it is without the
/// pattern. `write_through_the_range_changes_each_row_one_time` has the same rule for writes.
#[test]
fn key_of_a_different_term_stays() {
    let db = engines();
    for (from, step) in [
        // The other term is on the column of the pattern.
        ("g_asc WHERE a GLOB 'abc*' AND a = 'abcd'", "g_asc_a (a=?)"),
        (
            "k_e WHERE k = 1 AND e GLOB 'abc*' AND e IN ('ab', 'abc', 'abce')",
            "k_e_ke (k=? AND e=?)",
        ),
        (
            "a_n WHERE a IN (SELECT v FROM src) AND a GLOB 'abc*'",
            "a_n_a (a=?)",
        ),
        // FIXME: The key does not add the other bound of the range to the bound of the other
        // term. SQLite reads `a>? AND a<?`.
        ("g_asc WHERE a GLOB 'abc*' AND a > 'abcd'", "g_asc_a (a>?)"),
        ("g_asc WHERE a < 'abcd' AND a GLOB 'abc*'", "g_asc_a (a<?)"),
        // The other term is on the rowid or on a different index.
        (
            "a_n WHERE id IN (SELECT id FROM u) AND a GLOB 'abc*'",
            "KEY (rowid=?)",
        ),
        ("a_n WHERE n = 3 AND a GLOB 'abc*'", "a_n_n (n=?)"),
        // FIXME: The plan does not compare the range with the key of the other term. SQLite
        // reads the range on `a_n_a`.
        ("a_n WHERE id > 3 AND a GLOB 'abc*'", "KEY (rowid>?)"),
        ("a_n WHERE n > 3 AND a GLOB 'abc*'", "a_n_n (n>?)"),
        (
            "a_n WHERE (n BETWEEN 1 AND 2 OR n BETWEEN 4 AND 5) AND a GLOB 'abc*'",
            "MULTI-INDEX OR a_n (a_n_n, a_n_n)",
        ),
        // FIXME: The range is not added after the key of the other term. SQLite reads the range
        // after the key, and for `k_twice` on `k_twice_ke`.
        ("k_e WHERE k = 1 AND e GLOB 'abc*'", "k_e_ke (k=?)"),
        ("k_e WHERE k IS NULL AND e GLOB 'abc*'", "k_e_ke (k=?)"),
        ("k_e WHERE k IN (1, 2) AND e GLOB 'abc*'", "k_e_ke (k=?)"),
        (
            "k_e_desc WHERE k = 1 AND e GLOB 'abc*'",
            "k_e_desc_ke (k=?)",
        ),
        ("k_l WHERE k = 1 AND l LIKE 'abc%'", "k_l_kl (k=?)"),
        (
            "k_j_a WHERE k = 1 AND j IS NULL AND a GLOB 'abc*'",
            "k_j_a_kja (k=? AND j=?)",
        ),
        ("k_twice WHERE k = 1 AND e GLOB 'abc*'", "k_twice_k (k=?)"),
    ] {
        assert_step_and_rows(&db, &format!("SELECT * FROM {from}"), step);
    }
    // A parameter key also stays. A parameter with no value is NULL, so no row matches.
    let sql = "SELECT id FROM k_e WHERE k = ?1 AND e GLOB 'abc*'";
    assert_that!(plan(&db, sql)).has_step_containing("k_e_ke (k=?)");
    assert_that!(limbo_exec_rows(&db.turso, sql)).is_empty();
}

/// The statistics show that `n = 1` keeps a quarter of the rows, which is more than the estimate
/// of a prefix range. But the plan keeps the key on `n`.
///
/// In `sk`, the plan without the pattern is a scan of the table, not the IN seek on `sk_k`. With
/// `ORDER BY f`, the range removes the sort and takes the place of the scan, as in SQLite.
/// Without the ORDER BY, the costs keep the scan of the table.
///
/// In `kt`, the statistics show that `k = 1` keeps most rows, so the plan without the pattern
/// scans the table. The search with the range must not take the range after the key of `k` in
/// `kt_ke`, so it takes the range of `kt_e`.
#[test]
fn prefix_range_with_statistics() {
    let db = engines();
    // 200 rows, so that a scan costs more than the range.
    execute_batch(
        &db,
        "CREATE TABLE st(id INTEGER PRIMARY KEY, a TEXT, n INT);
         CREATE INDEX st_a ON st(a); CREATE INDEX st_n ON st(n);
         WITH RECURSIVE s(i) AS (SELECT 1 UNION ALL SELECT i + 1 FROM s WHERE i < 200)
         INSERT INTO st SELECT i, 'ab' || char(97 + i % 5) || i, i % 4 FROM s;
         CREATE TABLE sk(id INTEGER PRIMARY KEY, f TEXT, k INT);
         CREATE INDEX sk_f ON sk(f); CREATE INDEX sk_k ON sk(k);
         CREATE TABLE sk_in(x INT); INSERT INTO sk_in VALUES (1), (2);
         WITH RECURSIVE s(i) AS (SELECT 1 UNION ALL SELECT i + 1 FROM s WHERE i < 100)
         INSERT INTO sk SELECT i, CASE WHEN i % 2 = 0 THEN 'abc' ELSE 'zz' END || i, i % 10 FROM s;
         CREATE TABLE kt(id INTEGER PRIMARY KEY, k INT, e TEXT, pad TEXT);
         CREATE INDEX kt_ke ON kt(k, e); CREATE INDEX kt_e ON kt(e);
         WITH RECURSIVE s(i) AS (SELECT 1 UNION ALL SELECT i + 1 FROM s WHERE i < 300)
         INSERT INTO kt SELECT i, CASE WHEN i % 50 = 0 THEN 2 ELSE 1 END,
          CASE WHEN i % 3 = 0 THEN 'abc' ELSE 'zz' END || i, 'pad' FROM s;
         ANALYZE",
    );
    for (term, step) in [
        ("a GLOB 'abc*'", "st_a (a>=? AND a<?)"),
        // FIXME: The plan does not compare the range with the key of the other term, also when
        // the statistics give the rows of that key. SQLite reads the range on `st_a`.
        ("a GLOB 'abc*' AND n = 1", "st_n (n=?)"),
    ] {
        assert_step_and_rows(&db, &format!("SELECT id FROM st WHERE {term}"), step);
    }
    let sql = "SELECT * FROM sk WHERE f GLOB 'abc*' AND k IN (SELECT x FROM sk_in) ORDER BY f";
    assert_that!(plan(&db, sql))
        .has_step_containing("sk_f (f>=? AND f<?)")
        .has_no_step_containing("ORDER BY");
    assert_ordered_rows(&db, sql);
    // FIXME: With the statistics, the costs keep the scan of this small table. Without ANALYZE,
    // the plan reads the range. SQLite reads the range.
    assert_step_and_rows(&db, "SELECT * FROM sk WHERE f GLOB 'abc*'", "SCAN sk");
    // As in `key_of_a_different_term_stays`, the range does not come after the key of the other
    // term. SQLite reads `k=? AND e>? AND e<?` on `kt_ke`.
    let sql = "SELECT * FROM kt WHERE k = 1 AND e GLOB 'abc*'";
    assert_step_and_rows(&db, sql, "kt_e (e>=? AND e<?)");
    // With the statistics and the IN filter, the search with the range takes the range and a
    // sort. The scan in the order of the statement stays, as in
    // `scan_in_the_order_of_another_index_stays`. SQLite reads the range and sorts.
    let sql =
        "SELECT id FROM st WHERE a GLOB 'abc*' AND id IN (1, 2, 3, 4, 5, 6, 7, 8) ORDER BY id";
    assert_that!(plan(&db, sql))
        .named(sql)
        .has_step_containing("SCAN st")
        .has_no_step_containing("USE ");
    assert_ordered_rows(&db, sql);
}

/// Each term is on the column of an index or on the rowid, and only the rule that the comment
/// names keeps the range away. The unit test of `Comparison::prefix_range` has the patterns and
/// the ESCAPE characters that give no range.
#[test]
fn term_outside_the_rules_keeps_the_scan() {
    let db = engines();
    for (table, term) in [
        // The index is not in the order of the range.
        ("aff", "t LIKE 'abc%'"),
        ("aff", "r GLOB 'abc*'"),
        ("l_asc", "b GLOB 'abc*'"),
        // The column can hold a number, which matches by its text. The text of the infinity
        // starts with a letter, so the first character of the prefix makes no difference.
        ("aff", "i GLOB '1*'"),
        ("aff", "i GLOB 'a*'"),
        ("aff", "u GLOB 'abc*'"),
        ("aff", "id GLOB '1*'"),
        // The pattern or the ESCAPE operand is not a string literal.
        ("aff", "t GLOB ?1"),
        ("aff", "t GLOB 'abc' || '*'"),
        ("aff", "t GLOB 123"),
        ("aff", "t GLOB NULL"),
        ("aff", "t GLOB ('abc*')"),
        ("aff", "t GLOB 'abc*' COLLATE BINARY"),
        ("l_asc", "b LIKE 'abc%' ESCAPE ?1"),
        // The left operand is not a column name alone.
        ("aff", "+t GLOB 'abc*'"),
        ("aff", "t || '' GLOB 'abc*'"),
        ("aff", "(t) GLOB 'abc*'"),
        ("aff", "t COLLATE BINARY GLOB 'abc*'"),
        // A virtual generated column is not a key column for a term.
        ("gen", "v GLOB 'abc*'"),
        // The range is made only for a column, not for the expression of an index.
        ("expr_key", "lower(a) GLOB 'abc*'"),
        // The term is not the operator with the column on the left.
        ("aff", "t NOT GLOB 'abc*'"),
        ("aff", "'abc*' GLOB t"),
        ("aff", "glob('abc*', t)"),
        ("aff", "like('abc%', t)"),
    ] {
        let sql = format!("SELECT id FROM {table} WHERE {term}");
        assert_that!(plan(&db, &sql)).named(&sql).scans_table(table);
    }
}

/// Two rules that are narrower than the rules of SQLite. A range would lose rows here, and the
/// index range of SQLite does lose them, so the reference is SQLite with NOT INDEXED.
#[test]
fn scan_returns_the_rows_that_a_range_would_lose() {
    let db = engines();
    for (table, term, ids) in [
        // The matcher reads the real infinity as `Inf`, but SQLite seeks to the text `I`, and the
        // key of the infinity is a number, which is before each text.
        ("inf", "i GLOB 'I*'", vec![row![1], row![2]]),
        // The matcher reads the byte A9 alone as `©`, but SQLite seeks to C2 A9, the bytes of `©`.
        ("not_ascii", "t LIKE '©%'", vec![row![1], row![2], row![3]]),
    ] {
        let sql = format!("SELECT id FROM {table} WHERE {term}");
        assert_that!(plan(&db, &sql)).named(&sql).scans_table(table);
        assert_that!(sorted(limbo_exec_rows(&db.turso, &sql)))
            .named(&sql)
            .is_equal_to(ids.clone());
        let scan = format!("SELECT id FROM {table} NOT INDEXED WHERE {term}");
        assert_that!(sorted(sqlite_exec_rows(&db.sqlite, &scan)))
            .named(&scan)
            .is_equal_to(ids);
    }
}

/// The planner takes a term that each branch of an OR has out of the OR, and the range of that
/// term is the key. sqlite3 3.50.4 loses the BLOB row 30 of this range, so the reference is
/// SQLite with NOT INDEXED.
#[test]
fn term_of_each_branch_of_an_or_reads_the_range() {
    let db = engines();
    for (table, term, step) in [
        ("g_asc", "a GLOB 'abc*'", G_ASC),
        ("l_asc", "b LIKE 'abc%'", L_ASC),
    ] {
        let sql = |from: &str| {
            format!("SELECT id FROM {from} WHERE ({term} AND n = 2) OR ({term} AND n = 30)")
        };
        let indexed = sql(table);
        let scan = sql(&format!("{table} NOT INDEXED"));
        assert_that!(plan(&db, &indexed))
            .named(&indexed)
            .has_step_containing(step);
        assert_that!(sorted(limbo_exec_rows(&db.turso, &indexed)))
            .named(&indexed)
            .is_equal_to(vec![row![2], row![30]]);
        assert_that!(sorted(sqlite_exec_rows(&db.sqlite, &scan)))
            .named(&scan)
            .is_equal_to(vec![row![2], row![30]]);
    }
}

/// In a loop over the range, the terms run in the same order as in a scan of the table, and a
/// term that reads a subquery runs after the other terms. The index on `a` does not hold `n`. On
/// row 1, abs() fails and `n > 0` refuses the row, so the order of the terms decides if the
/// statement fails. The reference is the scan of Turso. The expected value of the first case
/// differs from SQLite on purpose: SQLite runs the terms that the index holds first, and fails.
/// The case with the subquery also differs from the scan of SQLite, for the reason in its FIXME.
/// `w` has the rows of the setup `written_order` of `like-glob-prefix-index-range.sqltest`, and
/// the second case is the case `range-shows-error-of-failing-term` of that file.
#[test]
fn range_runs_the_terms_in_the_order_of_a_scan() {
    let db = engines();
    execute_batch(
        &db,
        "CREATE TABLE w(id INTEGER PRIMARY KEY, a TEXT, n INT); CREATE INDEX w_a ON w(a);
         INSERT INTO w VALUES (1, 'ab-9223372036854775808', 0), (2, 'abc', 5), (3, 'ab-7', 2),
          (4, 'zz', 1), (5, x'61622D39', 3);
         CREATE TABLE w_zero(x INT); INSERT INTO w_zero VALUES (0);",
    );
    let fails = "abs(CAST(substr(a, 3) AS INTEGER)) >=";
    let rows = |ids: &[i64]| ids.iter().map(|id| vec![Value::Integer(*id)]).collect();
    for (terms, ids) in [
        (format!("n > 0 AND {fails} 0"), Some(rows(&[2, 3, 5]))),
        (format!("{fails} 0 AND n > 0"), None),
        // FIXME: Turso, also on main, runs each term that reads a subquery after the other terms.
        // SQLite runs only a term with a correlated subquery after the others (wherecode.c), so
        // its scan runs abs() on row 1 and fails.
        (
            format!("{fails} (SELECT x FROM w_zero) AND n > 0"),
            Some(rows(&[2, 3, 5])),
        ),
    ] {
        let sql = |from: &str| format!("SELECT id FROM {from} WHERE {terms} AND a GLOB 'ab*'");
        let outcome = |sql: &str| {
            limbo_exec_rows_fallible(&db.tmp_db, &db.turso, sql)
                .map(sorted)
                .ok()
        };
        let (range, scan) = (sql("w"), sql("w NOT INDEXED"));
        assert_that!(plan(&db, &range))
            .named(&range)
            .has_step_containing("SEARCH w USING INDEX w_a (a>=? AND a<?)");
        assert_that!(outcome(&range)).named(&range).is_equal_to(ids);
        assert_that!(outcome(&range))
            .named(&range)
            .is_equal_to(outcome(&scan));
    }
}

/// The cases of `like-glob-prefix-index-range.sqltest` that fail on a key of the range read the
/// range: a term with an ESCAPE operand that is refused tests the keys of the range of the other
/// term, and sum() adds the keys in the order of the index. The .sqltest file checks the errors.
#[test]
fn statement_that_fails_on_a_key_of_the_range_reads_the_range() {
    let db = engines_with(SQLTEST_SCHEMA);
    for (sql, step) in [
        (
            "SELECT id FROM l_asc WHERE b LIKE 'abc%' ESCAPE 'xy' AND b LIKE 'ab%'",
            "SEARCH l_asc USING COVERING INDEX l_asc_b (b>=? AND b<?)",
        ),
        (
            "SELECT sum(n) FROM s WHERE a GLOB 'ab*'",
            "SEARCH s USING INDEX s_a (a>=? AND a<?)",
        ),
    ] {
        assert_that!(plan(&db, sql))
            .named(sql)
            .has_step_containing(step);
    }
}

/// The statements of the trigger of `range-in-trigger` in `like-glob-prefix-index-range.sqltest`
/// read their ranges. The program of the INSERT holds the program of the trigger, and only a
/// range has an upper bound: `'abd'` for the UPDATE and `'abce'` for the DELETE.
#[test]
fn trigger_statements_read_the_range() {
    let db = TempDatabase::new_empty();
    let conn = db.connect_limbo();
    conn.prepare_execute_batch(
        "CREATE TABLE dup_asc(id INTEGER PRIMARY KEY, a TEXT);
         CREATE TABLE dup_desc(id INTEGER PRIMARY KEY, a TEXT);
         CREATE INDEX dup_asc_a ON dup_asc(a);
         CREATE INDEX dup_desc_a ON dup_desc(a DESC);
         CREATE TABLE start(x INT);
         CREATE TRIGGER write_ranges AFTER INSERT ON start BEGIN
          UPDATE dup_asc SET a = CAST(a || '!' AS BLOB) WHERE a GLOB 'abc*';
          DELETE FROM dup_desc WHERE a GLOB 'abcd*';
         END;",
    )
    .unwrap();
    assert_that!(limbo_exec_rows(
        &conn,
        "EXPLAIN INSERT INTO start VALUES (1)"
    ))
    .has_comment_containing("='abd'")
    .has_comment_containing("='abce'");
}

/// A subquery has its own plan with one table, and its loop runs one time for each outer row.
/// `k` has no index in `g_asc` and `l_asc`, so `k = u.id` is a filter and the range is the key.
/// The second outer row has its match only in the BLOB pass, so a loop that does not start
/// again at the first pass loses that match.
#[test]
fn subquery_reads_the_range_for_each_outer_row() {
    let db = engines();
    for (table, term, step) in [
        ("g_asc", "a GLOB 'abc*'", G_ASC),
        ("l_asc", "b LIKE 'abc%'", L_ASC),
    ] {
        let subquery = format!("FROM {table} WHERE k = u.id AND {term}");
        for sql in [
            format!("SELECT id FROM u WHERE EXISTS (SELECT 1 {subquery})"),
            format!("SELECT id FROM u WHERE NOT EXISTS (SELECT 1 {subquery})"),
            format!("SELECT id, (SELECT count(*) {subquery}) FROM u"),
        ] {
            assert_step_and_rows(&db, &sql, step);
        }
    }
}

/// The outer loop and the loop of the subquery each read a range, and each loop has its own BLOB
/// pass. `n` has no index, so `l.n <= g.n` is a filter. The outer rows of the BLOB pass count
/// keys of both passes of the subquery.
#[test]
fn outer_query_and_subquery_each_read_a_range() {
    let db = engines();
    for (outer, outer_step, inner, inner_step) in [
        ("g_asc", G_ASC, "l_asc", L_ASC),
        ("g_desc", G_DESC, "l_desc", L_DESC),
    ] {
        let sql = format!(
            "SELECT g.id, (SELECT count(*) FROM {inner} l WHERE l.n <= g.n AND l.b LIKE 'abc%')
             FROM {outer} g WHERE g.a GLOB 'ab*'"
        );
        assert_that!(plan(&db, &sql))
            .named(&sql)
            .has_step_containing(inner_step);
        assert_step_and_rows(&db, &sql, outer_step);
    }
}

/// The planner does not flatten a view, a CTE, a FROM subquery or an IN subquery that is not
/// correlated: each has its own plan with one table, and that plan reads the range.
#[test]
fn view_cte_and_uncorrelated_subquery_read_the_range() {
    let db = engines();
    for (sql, step) in [
        (
            "SELECT id FROM u WHERE id IN (SELECT n FROM g_asc WHERE a GLOB 'abc*')",
            G_ASC,
        ),
        ("SELECT id FROM v_abc", G_ASC),
        (
            "WITH c AS (SELECT id FROM g_asc WHERE a GLOB 'abc*') SELECT id FROM c",
            G_ASC,
        ),
        (
            "SELECT n FROM u JOIN (SELECT id, n FROM g_asc WHERE a GLOB 'abc*') s ON s.id = u.id",
            G_ASC,
        ),
        // FIXME: The planner does not move a term of the outer query into a view, so the pattern
        // reads no range. SQLite reads the range.
        ("SELECT id FROM v_all WHERE a GLOB 'abc*'", "SCAN g_asc"),
    ] {
        assert_step_and_rows(&db, sql, step);
    }
}

/// The range keeps the cost and the row estimate of the scan that it takes the place of. These
/// statements have no ORDER BY or GROUP BY, so the plans cost what the plans without the range
/// cost, and the choices of the outer query are the choices for the scan. On `f_d` the correlated
/// form of the subquery thus does not cost less than the form in which the subquery is a join,
/// and on `x_t` the EXISTS is a join as without the range. A join has two tables, so it reads no
/// range. SQLite does not make the joins, and reads the range for each outer row and on `x_t`.
#[test]
fn range_keeps_the_estimates_of_the_scan() {
    let db = engines();
    execute_batch(
        &db,
        "CREATE TABLE f_d(id INTEGER PRIMARY KEY, f TEXT, d INT);
         CREATE INDEX f_d_fd ON f_d(f, d);
         INSERT INTO f_d VALUES (1, 'abc', 1), (2, 'abd', 2), (3, x'616263', 2), (4, 'abcd', 0),
          (5, 'zz', 1);
         CREATE TABLE x_t(id INTEGER PRIMARY KEY, k INT, f TEXT);
         CREATE INDEX x_t_f ON x_t(f);
         WITH RECURSIVE s(i) AS (SELECT 1 UNION ALL SELECT i + 1 FROM s WHERE i < 20)
         INSERT INTO x_t SELECT i, i % 5, CASE WHEN i % 4 = 3 THEN 'abc' ELSE 'xyz' END || i FROM s;
         INSERT INTO x_t VALUES (21, 1, x'61626378');
         CREATE TABLE x_u(id INTEGER PRIMARY KEY, k INT);
         CREATE INDEX x_u_k ON x_u(k);
         INSERT INTO x_u VALUES (1, 1), (2, 3), (3, 3), (4, 6);",
    );
    let sql = "SELECT * FROM u \
               WHERE (SELECT count(*) FROM f_d WHERE f_d.d = u.y AND f_d.f GLOB 'abc*') > 0";
    assert_step_and_rows(&db, sql, "HASH JOIN f_d");
    assert_that!(plan(&db, sql)).has_no_step_containing("SUBQUERY");
    let sql =
        "SELECT * FROM x_t WHERE f GLOB 'abc*' AND EXISTS (SELECT 1 FROM x_u WHERE x_u.k = x_t.k)";
    assert_step_and_rows(&db, sql, "SCAN x_t");
    // The plan of a correlated EXISTS has no SUBQUERY step, so the program shows the join.
    assert_that!(limbo_exec_rows(&db.turso, &format!("EXPLAIN {sql}")))
        .named(sql)
        .has_comment_containing("semi-join");
}

/// A plan with two tables gets no range, a partial index gets none, and a branch of a
/// multi-index scan gets none. `g_asc` has only the index on the pattern column, so a key on it
/// would replace each step of `g_asc` below with a search.
#[test]
fn join_and_partial_index_keep_their_plan() {
    let db = engines();
    let (scan, hash) = ("SCAN g_asc", "HASH JOIN g_asc");
    for (from, step) in [
        ("g_asc JOIN u ON y = n WHERE a GLOB 'abc*'", scan),
        ("u LEFT JOIN g_asc ON n = y AND a GLOB 'abc*'", hash),
        ("u RIGHT JOIN g_asc ON n = y AND a GLOB 'abc*'", scan),
    ] {
        let sql = format!("SELECT g_asc.id, u.id FROM {from}");
        assert_step_and_rows(&db, &sql, step);
        assert_that!(plan(&db, &sql))
            .named(&sql)
            .has_no_step_containing("SEARCH g_asc");
    }
    for (sql, step) in [
        // FIXME: The planner makes a join of this EXISTS, so the plan has two tables and the
        // pattern gets no range. SQLite reads the range.
        (
            "SELECT id FROM g_asc \
             WHERE a GLOB 'abc*' AND EXISTS (SELECT 1 FROM u WHERE u.y = g_asc.n)",
            scan,
        ),
        // FIXME: A branch of a multi-index scan does not use a prefix range yet.
        ("SELECT id FROM g_asc WHERE id = 5 OR a GLOB 'abc*'", scan),
        // The predicate of `p_term_a` is the term, and the predicate of `p_other_a` is `n > 3`.
        (
            "SELECT id FROM p_term WHERE a GLOB 'abc*'",
            "SCAN p_term USING",
        ),
        (
            "SELECT id FROM p_other WHERE a GLOB 'abc*' AND n > 3",
            "SCAN p_other USING",
        ),
    ] {
        assert_step_and_rows(&db, sql, step);
    }
}

/// Each range has rows that the pattern does not match, and a write must not change them. An
/// UPDATE that changes the type of a key moves the row into the pass that the loop reads next.
/// With RETURNING, a write reads all its rows before it writes. Without RETURNING, a DELETE and
/// an UPDATE of `n` write in the loop, and the second run seeks after the writes of the first
/// run. Each write must change each row one time.
#[test]
fn write_through_the_range_changes_each_row_one_time() {
    let mut writes = Vec::new();
    for (table, column, term, later_pass) in [
        ("g_asc", "a", "a GLOB 'ab?d*'", "BLOB"),
        ("g_desc", "a", "a GLOB 'ab?d*'", "TEXT"),
        ("l_asc", "b", "b LIKE 'ab_d%'", "BLOB"),
    ] {
        for write in [
            format!("UPDATE {table} SET n = n + 1"),
            format!("UPDATE {table} SET {column} = CAST({column} AS {later_pass}), n = n + 1"),
            format!("UPDATE {table} SET {column} = 'zz' || {column}"),
            format!("DELETE FROM {table}"),
        ] {
            let step = format!("{table}_{column} ({column}>=? AND {column}<?)");
            for returning in ["", " RETURNING *"] {
                let sql = format!("{write} WHERE {term}{returning}");
                writes.push((table, sql, step.clone()));
            }
        }
    }
    // The key of the other term stays, as in `key_of_a_different_term_stays`.
    for (table, term, step) in [
        ("a_n", "id > 3 AND a GLOB 'abc*'", "KEY (rowid>?)"),
        (
            "a_n",
            "id IN (SELECT id FROM u) AND a GLOB 'abc*'",
            "KEY (rowid=?)",
        ),
        (
            "a_n",
            "a IN (SELECT v FROM src) AND a GLOB 'abc*'",
            "a_n_a (a=?)",
        ),
        ("k_e", "k = 1 AND e GLOB 'abc*'", "k_e_ke (k=?)"),
    ] {
        for write in [
            format!("UPDATE {table} SET n = n + 1"),
            format!("DELETE FROM {table}"),
        ] {
            writes.push((table, format!("{write} WHERE {term}"), step.to_string()));
        }
    }
    // The INSERT reads the range of the index that it writes to. Its new keys are BLOBs in the
    // range of the BLOB pass, which the loop reads after the text pass, so the statement must
    // read all its rows before it writes them.
    let sql = "INSERT INTO g_asc(a, n) SELECT CAST(a AS BLOB), n FROM g_asc WHERE a GLOB 'abc*'";
    writes.push(("g_asc", sql.to_string(), G_ASC.to_string()));
    // This plan has two tables, so it gets no range.
    let sql = "UPDATE g_asc SET n = u.y FROM u WHERE u.id = g_asc.id AND a GLOB 'abc*'";
    writes.push(("g_asc", sql.to_string(), "SCAN g_asc".to_string()));

    let db = engines();
    for (table, sql, step) in writes {
        // Each write starts from the rows of `SCHEMA`.
        execute_batch(&db, "BEGIN");
        // This runs the write and compares the rows of RETURNING, if it has one.
        assert_step_and_rows(&db, &sql, &step);
        let changes_and_table = format!("SELECT changes(), * FROM {table} ORDER BY id");
        assert_that!(limbo_exec_rows(&db.turso, &changes_and_table))
            .named(&sql)
            .is_equal_to(sqlite_exec_rows(&db.sqlite, &changes_and_table));
        assert_that!(limbo_exec_rows(&db.turso, "PRAGMA integrity_check"))
            .named(&sql)
            .is_equal_to(vec![row!["ok"]]);
        execute_batch(&db, "ROLLBACK");
    }
}

/// The matchers refuse this pattern because it is too long. No key starts with `zzz`, so a range
/// would be empty and would hide the error. SQLite reads an empty range and gives no error.
#[test]
fn error_of_a_pattern_that_is_too_long_stays() {
    let db = engines();
    let term = format!("a GLOB 'zzz[{}]*'", "d".repeat(49_995));
    let sql = format!("SELECT id FROM g_asc WHERE {term}");
    // Turso keeps the error of the scan. With a range, the error would depend on the keys of
    // the index.
    assert_that!(plan(&db, &sql)).scans_table("g_asc");
    assert_that!(sqlite_exec_rows(&db.sqlite, &sql)).is_empty();
    let error = limbo_exec_rows_fallible(&db.tmp_db, &db.turso, &sql).unwrap_err();
    assert_that!(error.to_string()).contains("LIKE or GLOB pattern too complex");
}

/// The matchers read a pattern up to its first NUL, so the prefix stops there. SQLite cannot
/// read this statement, so the scan of Turso gives the expected rows.
#[test]
fn prefix_stops_at_a_nul() {
    let db = engines();
    let sql = |table: &str| format!("SELECT id FROM {table} WHERE a GLOB 'ab\0c*'");
    let ids = |sql: &str| sorted(limbo_exec_rows(&db.turso, sql));
    assert_that!(db.sqlite.prepare(&sql("g_asc")).is_err()).is_true();
    assert_that!(plan(&db, &sql("g_asc"))).has_step_containing(G_ASC);
    assert_that!(plan(&db, &sql("g_asc NOT INDEXED"))).scans_table("g_asc");
    assert_that!(ids(&sql("g_asc"))).is_equal_to(ids(&sql("g_asc NOT INDEXED")));
}

fn engines() -> Engines {
    engines_with(SCHEMA)
}

fn engines_with(schema: &str) -> Engines {
    let tmp_db = TempDatabase::new_empty();
    let turso = tmp_db.connect_limbo();
    let sqlite = rusqlite::Connection::open_in_memory().unwrap();
    let db = Engines {
        tmp_db,
        turso,
        sqlite,
    };
    execute_batch(&db, schema);
    db
}

fn execute_batch(db: &Engines, sql: &str) {
    db.turso.prepare_execute_batch(sql).unwrap();
    db.sqlite.execute_batch(sql).unwrap();
}

/// Asserts that the plan of `sql` in Turso has `step`, and that `sql` gives the rows of SQLite
/// in any order.
fn assert_step_and_rows(db: &Engines, sql: &str, step: &str) {
    assert_that!(plan(db, sql))
        .named(sql)
        .has_step_containing(step);
    assert_that!(sorted(limbo_exec_rows(&db.turso, sql)))
        .named(sql)
        .is_equal_to(sorted(sqlite_exec_rows(&db.sqlite, sql)));
}

/// Asserts that `sql` gives the rows of SQLite in the order of SQLite.
fn assert_ordered_rows(db: &Engines, sql: &str) {
    assert_that!(limbo_exec_rows(&db.turso, sql))
        .named(sql)
        .is_equal_to(sqlite_exec_rows(&db.sqlite, sql));
}

fn plan(db: &Engines, sql: &str) -> Vec<Vec<Value>> {
    limbo_exec_rows(&db.turso, &format!("EXPLAIN QUERY PLAN {sql}"))
}

fn sorted(mut rows: Vec<Vec<Value>>) -> Vec<Vec<Value>> {
    rows.sort_by_key(|row| format!("{row:?}"));
    rows
}
