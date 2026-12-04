//! The type of an expression, by the rules of SQLite.

use turso_core::ast;
use turso_core::dialect::{
    array_valued_type, cast_type, field_type, first_and_third_arguments, iif_values, is_domain,
    literal_default_value, same_type_def, without_domain, BuiltinType, ExprType, ExprTyper,
};
use turso_core::function::{AggFunc, Func, ResultType, ReturnType, ScalarFunc, WindowFunc};
use turso_core::schema::Schema;
use turso_core::sync::Arc;
use turso_core::{Numeric, Value};

/// The type of `expr`. `expr` has no parentheses, unary plus or COLLATE around it.
pub fn type_of(expr: &ast::Expr, typer: &ExprTyper) -> ExprType {
    registered_equivalent(type_of_expression(expr, typer), typer)
}

/// `ty` with each engine type replaced by the registered type that PostgreSQL
/// gives the same values. An engine integer is int4, the integer that the
/// engine described before. A value of no type yet, such as a parameter, stays
/// `Any`, which the dialect reads as untyped.
fn registered_equivalent(ty: ExprType, typer: &ExprTyper) -> ExprType {
    match ty {
        ExprType::Builtin(builtin) => match builtin {
            BuiltinType::Integer => registered(typer, "int4"),
            BuiltinType::Boolean => registered(typer, "bool"),
            BuiltinType::Real => registered(typer, "float8"),
            BuiltinType::Decimal => registered(typer, "numeric"),
            BuiltinType::Text => registered(typer, "text"),
            BuiltinType::Blob => registered(typer, "bytea"),
            BuiltinType::Numeric => ExprType::Unknown,
            BuiltinType::Any => ty,
        },
        ExprType::Array {
            element,
            dimensions,
        } => ExprType::array(registered_equivalent(*element, typer), dimensions),
        other => other,
    }
}

fn type_of_expression(expr: &ast::Expr, typer: &ExprTyper) -> ExprType {
    match expr {
        ast::Expr::Literal(literal) => literal_type(literal, typer),
        // FIXME(registered-types): A column of a table that this statement does not
        // list, such as a column that a subquery reads while a clause of the outer
        // statement is checked, has no type in `ExprTyper`, and the affinity of its
        // declared type gives an engine type, which `type_of` then replaces by the
        // registered type of the same storage. That loses int2, int8 and every
        // other type that shares a storage. The type of a column found by its
        // table id, in any statement, replaces this, and a column with no type is
        // an error.
        ast::Expr::Column { table, column, .. } => typer
            .column_reference_type(*table, *column)
            .unwrap_or_else(|| typer.affinity_type(expr)),
        ast::Expr::RowId { .. } => registered(typer, "int8"),
        ast::Expr::Register { .. } | ast::Expr::Parameter(_) => {
            match typer.column_custom_type(expr) {
                Some(ty) => ty,
                None => typer
                    .register_column_type(expr)
                    .unwrap_or_else(|| typer.affinity_type(expr)),
            }
        }
        ast::Expr::Cast {
            type_name: Some(type_name),
            ..
        } => cast_type(type_name, typer.schema()),
        ast::Expr::Unary(op, inner) => match op {
            ast::UnaryOperator::Not => registered(typer, "bool"),
            ast::UnaryOperator::BitwiseNot => {
                let inner_type = typer.type_of(inner);
                custom_operator_type(expr, core::slice::from_ref(&inner_type), typer)
                    .unwrap_or(ExprType::Unknown)
            }
            ast::UnaryOperator::Negative => {
                let inner_type = typer.type_of(inner);
                custom_operator_type(expr, core::slice::from_ref(&inner_type), typer)
                    .unwrap_or(ExprType::Unknown)
            }
            ast::UnaryOperator::Positive => {
                unreachable!("without_wrappers looks through unary +")
            }
        },
        ast::Expr::Binary(lhs, op, rhs) => binary_type(lhs, op, rhs, expr, typer),
        ast::Expr::Case {
            when_then_pairs,
            else_expr,
            ..
        } => common_type(
            when_then_pairs
                .iter()
                .map(|(_, then)| then.as_ref())
                .chain(else_expr.as_deref()),
            typer,
        ),
        ast::Expr::FunctionCall { name, args, .. } => function_type(name, args, typer),
        ast::Expr::AggregateOfEnclosingQuery { call, .. } => typer.type_of(call),
        ast::Expr::SubqueryResult {
            subquery_id,
            query_type:
                ast::SubqueryType::RowValue {
                    num_regs: 1,
                    column,
                    ..
                },
            ..
        } => typer
            .row_value_subquery_type(*subquery_id, *column)
            .unwrap_or(ExprType::Unknown),
        // FULL JOIN ... USING (d): the value of `d` from whichever side has one.
        ast::Expr::MergedColumn(columns) => common_type(columns.iter().map(|c| c.as_ref()), typer),
        ast::Expr::FieldAccess {
            base,
            resolved: resolution,
            ..
        } => field_type(&typer.type_of(base), resolution, typer.schema()),
        // Like a comparison, these give 1, 0 or NULL. `x LIKE p` and `x GLOB p`
        // call like() and glob(), which do the same.
        ast::Expr::Between { .. }
        | ast::Expr::InList { .. }
        | ast::Expr::InSelect { .. }
        | ast::Expr::InTable { .. }
        | ast::Expr::IsNull(_)
        | ast::Expr::NotNull(_)
        | ast::Expr::Like {
            op: ast::LikeOperator::Like | ast::LikeOperator::Glob,
            ..
        }
        | ast::Expr::Exists(_)
        | ast::Expr::SubqueryResult {
            query_type: ast::SubqueryType::Exists { .. } | ast::SubqueryType::In { .. },
            ..
        } => registered(typer, "bool"),
        // `x REGEXP p` calls regexp(p, x), which an extension may define.
        ast::Expr::Like {
            op: ast::LikeOperator::Regexp,
            lhs,
            rhs,
            ..
        } => function_type(
            &ast::Name::exact(String::from("regexp")),
            &[rhs.clone(), lhs.clone()],
            typer,
        ),
        // MATCH is only allowed as an FTS index query, which gives no value.
        ast::Expr::Like {
            op: ast::LikeOperator::Match,
            ..
        } => ExprType::Unknown,
        // RAISE stops the statement and gives no value, so like NULL it adds no
        // kind to a CASE or coalesce: `coalesce(CAST(value AS integer),
        // RAISE(ABORT, 'bad'))` is an integer.
        ast::Expr::Raise(..) => ExprType::Null,
        ast::Expr::FunctionCallStar { name, .. } => {
            proc_result_type(name.as_str(), 0, typer).unwrap_or(ExprType::Unknown)
        }
        // `CAST(x AS)`, a SQLite cast with no type name.
        ast::Expr::Cast {
            type_name: None, ..
        } => ExprType::Unknown,
        ast::Expr::Id(name) | ast::Expr::Name(name) => typer.name_type(name.as_str()),
        // Not bound or planned yet: subqueries and `DEFAULT`.
        ast::Expr::Qualified(..)
        | ast::Expr::DoublyQualified(..)
        | ast::Expr::Subquery(_)
        | ast::Expr::Default => ExprType::NotKnownYet,
        ast::Expr::Parenthesized(_)
        | ast::Expr::SubqueryResult {
            query_type: ast::SubqueryType::RowValue { .. },
            ..
        } => ExprType::RowValue,
        ast::Expr::Collate(..) => unreachable!("without_wrappers looks through COLLATE"),
        ast::Expr::Array { .. } | ast::Expr::Subscript { .. } => {
            unreachable!("Array and Subscript are desugared into function calls by the parser")
        }
    }
}

fn literal_type(literal: &ast::Literal, typer: &ExprTyper) -> ExprType {
    match literal {
        ast::Literal::Null => ExprType::Null,
        ast::Literal::String(_) => ExprType::Untyped,
        ast::Literal::Blob(_) => registered(typer, "bytea"),
        ast::Literal::True | ast::Literal::False => registered(typer, "bool"),
        ast::Literal::Numeric(_) => match literal_default_value(literal) {
            Ok(Value::Numeric(Numeric::Integer(value))) => registered(
                typer,
                if i32::try_from(value).is_ok() {
                    "int4"
                } else {
                    "int8"
                },
            ),
            _ => registered(typer, "numeric"),
        },
        ast::Literal::CurrentDate => registered(typer, "date"),
        ast::Literal::CurrentTimestamp => registered(typer, "timestamptz"),
        ast::Literal::CurrentTime | ast::Literal::Keyword(_) => ExprType::Unknown,
    }
}

fn registered(typer: &ExprTyper, name: &str) -> ExprType {
    typer
        .registered_type(name)
        .unwrap_or_else(|| panic!("the schema registers {name}"))
}

fn binary_type(
    lhs: &ast::Expr,
    op: &ast::Operator,
    rhs: &ast::Expr,
    expr: &ast::Expr,
    typer: &ExprTyper,
) -> ExprType {
    use ast::Operator;
    match op {
        Operator::Add
        | Operator::Subtract
        | Operator::Multiply
        | Operator::Divide
        | Operator::Modulus => {
            let types = [typer.type_of(lhs), typer.type_of(rhs)];
            custom_operator_type(expr, &types, typer).unwrap_or(ExprType::Unknown)
        }
        Operator::BitwiseAnd | Operator::BitwiseOr | Operator::LeftShift | Operator::RightShift => {
            let types = [typer.type_of(lhs), typer.type_of(rhs)];
            custom_operator_type(expr, &types, typer).unwrap_or(ExprType::Unknown)
        }
        Operator::BitwiseNot => ExprType::Unknown,
        Operator::Equals
        | Operator::NotEquals
        | Operator::Less
        | Operator::LessEquals
        | Operator::Greater
        | Operator::GreaterEquals
        | Operator::Is
        | Operator::IsNot
        | Operator::And
        | Operator::Or
        | Operator::ArrayContains
        | Operator::ArrayOverlap => registered(typer, "bool"),
        // `||` joins arrays when either side is an array.
        Operator::Concat => {
            let types = [typer.type_of(lhs), typer.type_of(rhs)];
            if let Some(ty) = custom_operator_type(expr, &types, typer) {
                return ty;
            }
            let [lhs, rhs] = types.map(|ty| array_valued_type(ty, typer.schema()));
            if lhs.is_array() {
                return lhs;
            }
            if rhs.is_array() {
                return rhs;
            }
            registered(typer, "text")
        }
        Operator::ArrowRight | Operator::ArrowRightShift => {
            let types = [typer.type_of(lhs), typer.type_of(rhs)];
            custom_operator_type(expr, &types, typer).unwrap_or(ExprType::Unknown)
        }
    }
}

/// The type of the operator expression `expr` when a custom type's function runs
/// it: what the function returns. `None` means SQLite's operator runs. An
/// operator that does not exist, such as `date * 2`, has no type: emitting it
/// fails. `types` are the operands' types.
fn custom_operator_type(
    expr: &ast::Expr,
    types: &[ExprType],
    typer: &ExprTyper,
) -> Option<ExprType> {
    let result = match typer.operator_call_result(expr, types) {
        Ok(Some(result)) => Ok(Some(result)),
        Ok(None) => typer.chosen_operator_result(expr, types),
        Err(error) => Err(error),
    };
    match result {
        Ok(Some(result)) => Some(call_result_type(&result, typer.schema())),
        Ok(None) => None,
        Err(_) => Some(ExprType::Unknown),
    }
}

/// The type that every row of `pg_proc` named `name` with `arg_count` arguments
/// returns, when they all return the same registered type.
fn proc_result_type(name: &str, arg_count: usize, typer: &ExprTyper) -> Option<ExprType> {
    let mut rows = crate::procs::PROCS
        .iter()
        .filter(|row| row.name.eq_ignore_ascii_case(name))
        .filter(|row| row.variadic_type != 0 || row.arg_types.len() == arg_count);
    let result = rows.next()?.result;
    if rows.any(|row| row.result != result) {
        return None;
    }
    typer.registered_type(crate::catalog::pg_type_name(result)?)
}

fn function_type(name: &ast::Name, args: &[Box<ast::Expr>], typer: &ExprTyper) -> ExprType {
    if let Some(ty) = proc_result_type(name.as_str(), args.len(), typer) {
        return ty;
    }
    let Ok(Some(func)) = typer.resolve_function(name.as_str(), args.len()) else {
        return ExprType::Unknown;
    };
    match func {
        Func::Scalar(ScalarFunc::Array) => {
            ExprType::array(common_type(args.iter().map(|arg| arg.as_ref()), typer), 1)
        }
        Func::Scalar(ScalarFunc::StringToArray) => ExprType::array(registered(typer, "text"), 1),
        Func::Agg(AggFunc::ArrayAgg) => ExprType::array(
            args.first()
                .map_or(ExprType::Unknown, |arg| typer.type_of(arg)),
            1,
        ),
        Func::Window(WindowFunc::FirstValue | WindowFunc::LastValue | WindowFunc::NthValue) => args
            .first()
            .map_or(ExprType::Unknown, |arg| typer.type_of(arg)),
        func => result_type(func.result_type(), args, typer),
    }
}

/// The type of a call to a function, from the way its result type follows
/// from its arguments.
fn result_type(result_type: ResultType, args: &[Box<ast::Expr>], typer: &ExprTyper) -> ExprType {
    let any = ExprType::Unknown;
    // A call with the wrong number of arguments is reported when it is translated.
    let first_argument = || args.first().map(|arg| typer.type_of(arg));
    match result_type {
        ResultType::Declared(return_type) => declared_return_type(return_type, args, typer),
        ResultType::FirstArgument => first_argument().unwrap_or(any),
        // PostgreSQL resolves a domain argument as its base type.
        ResultType::Argument(index) => args.get(index).map_or(any, |arg| {
            let ty = typer.type_of(arg);
            if typer.in_statement() {
                without_domain(ty, typer.schema())
            } else {
                ty
            }
        }),
        ResultType::OneOfTheArguments => common_type(args.iter().map(|arg| arg.as_ref()), typer),
        ResultType::OneOfTheIifValues => {
            common_type(iif_values(args).map(|arg| arg.as_ref()), typer)
        }
        ResultType::OneOfTheFirstAndThirdArguments => common_type(
            first_and_third_arguments(args).map(|arg| arg.as_ref()),
            typer,
        ),
        ResultType::NumberOfTheFirstArgumentsType => match first_argument() {
            Some(ty) => negated_type(ty),
            None => any,
        },
        ResultType::AbsOfTheFirstArgument => match first_argument() {
            Some(ExprType::Builtin(BuiltinType::Text | BuiltinType::Blob) | ExprType::Untyped) => {
                registered(typer, "float8")
            }
            // abs of a custom type has the type of `-x`, so numeric's operators
            // still apply to `n + abs(n)`.
            Some(ty) => negated_type(ty),
            None => any,
        },
        ResultType::RealForARealArgument => {
            let is_real = |arg: &ast::Expr| match typer.type_of(arg) {
                ExprType::Builtin(BuiltinType::Real) => true,
                ExprType::Custom { type_def, .. } => {
                    matches!(type_def.name.as_str(), "float4" | "float8")
                }
                _ => false,
            };
            // A text or blob is not an exact number, so it is converted to a real.
            let first_is_not_a_number = matches!(
                first_argument(),
                Some(ExprType::Builtin(BuiltinType::Text | BuiltinType::Blob))
            );
            if first_is_not_a_number || args.iter().any(|arg| is_real(arg)) {
                registered(typer, "float8")
            } else {
                any
            }
        }
        ResultType::TextOrBlobLikeTheFirstArgument => match first_argument() {
            Some(ty @ (ExprType::Builtin(BuiltinType::Blob) | ExprType::Null)) => ty,
            Some(
                ExprType::Builtin(
                    BuiltinType::Integer
                    | BuiltinType::Boolean
                    | BuiltinType::Real
                    | BuiltinType::Numeric
                    | BuiltinType::Decimal
                    | BuiltinType::Text,
                )
                | ExprType::Untyped,
            ) => registered(typer, "text"),
            _ => any,
        },
        ResultType::ElementOfTheFirstArgument => match first_argument() {
            Some(ExprType::Array {
                element,
                dimensions,
            }) => ExprType::array(*element, dimensions - 1),
            _ => any,
        },
        ResultType::Unknown => any,
    }
}

/// The type of a call to a function that declares the type it returns.
fn declared_return_type(
    return_type: ReturnType,
    args: &[Box<ast::Expr>],
    typer: &ExprTyper,
) -> ExprType {
    match return_type {
        ReturnType::Integer => registered(typer, "int4"),
        ReturnType::Boolean => registered(typer, "bool"),
        ReturnType::Real => registered(typer, "float8"),
        ReturnType::Text => registered(typer, "text"),
        ReturnType::Blob => registered(typer, "bytea"),
        // A function may name a type created with CREATE TYPE that this
        // schema doesn't have; then nothing is known about its values.
        ReturnType::Custom(type_name) => match typer.schema().get_type_def_unchecked(type_name) {
            Some(type_def) => ExprType::Custom {
                type_def: Arc::clone(type_def),
                params: Vec::new(),
            },
            None => ExprType::Unknown,
        },
        // An array of the type of the array argument: array_prepend(element,
        // array) and array_cat(array1, array2) take it second when the first
        // is not one.
        ReturnType::Array => args
            .iter()
            .map(|arg| typer.type_of(arg))
            .find(ExprType::is_array)
            .unwrap_or_else(|| ExprType::array(ExprType::Unknown, 1)),
    }
}

/// The type of a value that comes from one of several expressions, such as the
/// branches of a CASE or the arguments of COALESCE. The dialect chooses the
/// type when the inputs have different types. When it chooses none, they have
/// one type.
fn common_type<'e>(exprs: impl Iterator<Item = &'e ast::Expr>, typer: &ExprTyper) -> ExprType {
    let exprs: Vec<&ast::Expr> = exprs.collect();
    if let Some(ty) = typer.chosen_common_type(&exprs) {
        return ty;
    }
    same_type(
        exprs.into_iter().map(|expr| typer.type_of(expr)),
        typer.schema(),
    )
}

/// The type that inputs of one type have. NULLs do not count. An array wins
/// over anything else, and two arrays give an array of the type of their
/// elements. A string literal is a value of the type it is next to. Inputs of
/// different types have no type.
fn same_type(types: impl Iterator<Item = ExprType>, schema: &Schema) -> ExprType {
    let mut common: Option<ExprType> = None;
    for ty in types {
        common = Some(match (common, ty) {
            (None, ty) | (Some(ExprType::Null), ty) => ty,
            (Some(common), ExprType::Null) => common,
            (
                Some(ExprType::Array {
                    element: a,
                    dimensions: a_dimensions,
                }),
                ExprType::Array {
                    element: b,
                    dimensions: b_dimensions,
                },
            ) => ExprType::array(
                same_element_type(*a, *b, schema),
                a_dimensions.max(b_dimensions),
            ),
            (Some(common @ ExprType::Array { .. }), _) => common,
            (_, ty @ ExprType::Array { .. }) => ty,
            (Some(common), ty) => same_scalar_type(common, ty, schema),
        });
    }
    common.unwrap_or(ExprType::Null)
}

fn same_element_type(a: ExprType, b: ExprType, schema: &Schema) -> ExprType {
    match (a, b) {
        (a, b) if a.is_unknown_element() => b,
        (a, b) if b.is_unknown_element() => a,
        (a, b) => same_scalar_type(a, b, schema),
    }
}

fn same_scalar_type(a: ExprType, b: ExprType, schema: &Schema) -> ExprType {
    match (a, b) {
        (ExprType::Unknown | ExprType::RowValue, _)
        | (_, ExprType::Unknown | ExprType::RowValue) => ExprType::Unknown,
        (ExprType::NotKnownYet, _) | (_, ExprType::NotKnownYet) => ExprType::NotKnownYet,
        (ExprType::Untyped, ExprType::Untyped) => ExprType::Untyped,
        (
            ExprType::Custom {
                type_def,
                params: a_params,
            },
            ExprType::Custom {
                type_def: b_type_def,
                params: b_params,
            },
        ) if same_type_def(&type_def, &b_type_def) => ExprType::Custom {
            type_def,
            params: if a_params == b_params {
                a_params
            } else {
                Vec::new()
            },
        },
        (custom @ ExprType::Custom { .. }, ExprType::Untyped)
        | (ExprType::Untyped, custom @ ExprType::Custom { .. }) => custom,
        (a, b) if is_domain(&a) || is_domain(&b) => {
            same_scalar_type(without_domain(a, schema), without_domain(b, schema), schema)
        }
        _ => ExprType::Unknown,
    }
}

/// The type of `-x` and `abs(x)`: the type of `x`.
fn negated_type(ty: ExprType) -> ExprType {
    match ty {
        ExprType::Custom { .. } | ExprType::NotKnownYet => ty,
        ExprType::Builtin(_)
        | ExprType::Array { .. }
        | ExprType::Untyped
        | ExprType::Null
        | ExprType::Unknown
        | ExprType::RowValue => ExprType::Unknown,
    }
}

/// The type a function returns. Unlike a CAST target, a custom type needs no
/// arguments: `numeric_add` returns a numeric of any precision and scale.
fn call_result_type(type_name: &ast::Type, schema: &Schema) -> ExprType {
    match schema.get_type_def_unchecked(&type_name.name) {
        Some(type_def) => ExprType::Custom {
            type_def: Arc::clone(type_def),
            params: Vec::new(),
        },
        None => ExprType::Unknown,
    }
}
