//! Parse-back check for the Rust AST printer (Leanto/Backend/RustAst.lean).
//!
//! usage: rs-ast <log> <crate-src-dir>
//!
//! `<log>` is what `LEANTO_RS_AST_LOG` collected while leanto generated the
//! crate: one line per function, tab separated:
//!   module, file, name, outcome, original|prepared, rust identifier, canonical form
//! For each `accepted` function the file `<crate-src-dir>/<file minus src/>` is
//! parsed with `syn`, the function's body is written in the canonical form (every
//! compound expression in parentheses, no whitespace) from the syntax tree, and
//! compared with the canonical form Lean wrote from its own tree. A mismatch means
//! the printer's text does not parse to the tree it was printed from.
use quote::ToTokens;
use std::collections::HashMap;
use std::process::ExitCode;
use syn::{BinOp, Expr, FieldValue, Member, Pat, Stmt, UnOp};

fn strip(s: &str) -> String {
    s.chars().filter(|c| !matches!(c, ' ' | '\t' | '\r' | '\n')).collect()
}

fn flat<T: ToTokens>(t: &T) -> String {
    strip(&t.to_token_stream().to_string())
}

fn binop(op: &BinOp) -> String {
    flat(op)
}

fn args(es: &syn::punctuated::Punctuated<Expr, syn::Token![,]>) -> String {
    es.iter().map(expr).collect::<Vec<_>>().join(",")
}

fn expr(e: &Expr) -> String {
    match e {
        Expr::Paren(p) => expr(&p.expr),
        Expr::Group(g) => expr(&g.expr),
        Expr::Path(_) | Expr::Lit(_) => flat(e),
        Expr::Binary(b) => {
            // `x += k` is a statement form, not an operand
            if matches!(b.op, BinOp::AddAssign(_)) {
                return format!("{}{}{}", expr(&b.left), binop(&b.op), expr(&b.right));
            }
            format!("({}{}{})", expr(&b.left), binop(&b.op), expr(&b.right))
        }
        // a negative literal is one literal token to the printer
        Expr::Unary(u) if matches!(u.op, UnOp::Neg(_)) && matches!(&*u.expr, Expr::Lit(_)) => flat(e),
        Expr::Unary(u) => {
            let op = match u.op {
                UnOp::Deref(_) => "*",
                UnOp::Not(_) => "!",
                UnOp::Neg(_) => "-",
                _ => "?",
            };
            format!("({}{})", op, expr(&u.expr))
        }
        Expr::Reference(r) => {
            let m = if r.mutability.is_some() { "mut" } else { "" };
            format!("(&{}{})", m, expr(&r.expr))
        }
        Expr::Cast(c) => format!("({}as{})", expr(&c.expr), flat(&c.ty)),
        Expr::Call(c) => format!("{}({})", expr_callee(&c.func), args(&c.args)),
        Expr::MethodCall(m) => {
            let turbofish = match &m.turbofish {
                Some(t) => flat(t),
                None => String::new(),
            };
            format!("{}.{}{}({})", expr(&m.receiver), m.method, turbofish, args(&m.args))
        }
        Expr::Field(f) => {
            let name = match &f.member {
                Member::Named(i) => i.to_string(),
                Member::Unnamed(i) => i.index.to_string(),
            };
            format!("{}.{}", expr(&f.base), name)
        }
        Expr::Index(i) => format!("{}[{}]", expr(&i.expr), expr(&i.index)),
        Expr::Tuple(t) => format!("({})", args(&t.elems)),
        Expr::Struct(s) => {
            let fields: Vec<String> = s.fields.iter().map(field_value).collect();
            let base = match &s.rest {
                Some(r) => format!("..{}", expr(r)),
                None => String::new(),
            };
            let mut inner = fields.join(",");
            if !base.is_empty() {
                if !inner.is_empty() {
                    inner.push(',');
                }
                inner.push_str(&base);
            }
            format!("{}{{{}}}", flat(&s.path), inner)
        }
        Expr::Macro(m) => flat(m),
        Expr::Assign(a) => format!("{}={}", expr(&a.left), expr(&a.right)),
        Expr::Return(r) => match &r.expr {
            Some(x) => format!("return{}", expr(x)),
            None => "return".to_string(),
        },
        Expr::If(i) => {
            let mut s = format!("if{}{{{}}}", expr(&i.cond), block_stmts(&i.then_branch.stmts));
            if let Some((_, els)) = &i.else_branch {
                match &**els {
                    Expr::If(_) => s.push_str(&format!("else{}", expr(els))),
                    Expr::Block(b) => s.push_str(&format!("else{{{}}}", block_stmts(&b.block.stmts))),
                    other => s.push_str(&format!("else{}", expr(other))),
                }
            }
            s
        }
        Expr::Loop(l) => format!("loop{{{}}}", block_stmts(&l.body.stmts)),
        Expr::Match(m) => {
            let arms: String = m
                .arms
                .iter()
                .map(|a| {
                    let body = match &*a.body {
                        Expr::Block(b) => block_stmts(&b.block.stmts),
                        Expr::Return(_) => format!("{};", expr(&a.body)),
                        other => expr(other),
                    };
                    format!("{}=>{{{}}}", flat(&a.pat), body)
                })
                .collect();
            format!("match{}{{{}}}", expr(&m.expr), arms)
        }
        Expr::Continue(_) => "continue".to_string(),
        // a closure: `move`, its parameter patterns, its body (a block keeps its braces)
        Expr::Closure(c) => {
            let ps: Vec<String> = c.inputs.iter().map(pat).collect();
            format!("{}|{}|{}", if c.capture.is_some() { "move" } else { "" }, ps.join(","), expr(&c.body))
        }
        Expr::Block(b) => format!("{{{}}}", block_stmts(&b.block.stmts)),
        other => format!("<<{}>>", flat(other)),
    }
}

fn expr_callee(e: &Expr) -> String {
    match e {
        Expr::Path(_) => flat(e),
        other => expr(other),
    }
}

fn field_value(f: &FieldValue) -> String {
    let name = match &f.member {
        Member::Named(i) => i.to_string(),
        Member::Unnamed(i) => i.index.to_string(),
    };
    if f.colon_token.is_none() {
        name
    } else {
        format!("{}:{}", name, expr(&f.expr))
    }
}

fn pat(p: &Pat) -> String {
    match p {
        Pat::Ident(i) => format!("{}{}", if i.mutability.is_some() { "mut" } else { "" }, i.ident),
        Pat::Type(t) => format!("{}:{}", pat(&t.pat), flat(&t.ty)),
        Pat::Tuple(t) => format!("({})", t.elems.iter().map(pat).collect::<Vec<_>>().join(",")),
        other => flat(other),
    }
}

fn block_stmts(stmts: &[Stmt]) -> String {
    stmts.iter().map(stmt).collect::<Vec<_>>().join("")
}

fn stmt(s: &Stmt) -> String {
    match s {
        Stmt::Local(l) => {
            let init = match &l.init {
                Some(i) => format!("={}", expr(&i.expr)),
                None => String::new(),
            };
            format!("let{}{};", pat(&l.pat), init)
        }
        Stmt::Expr(e, semi) => {
            let t = expr(e);
            // `x += k;` and `x = e;` are statements; an `if` or `loop` has no `;`
            match (e, semi.is_some()) {
                (Expr::If(_) | Expr::Loop(_) | Expr::Match(_), _) => t,
                (_, true) => format!("{};", t),
                (_, false) => t,
            }
        }
        Stmt::Macro(m) => format!("{}{}", flat(&m.mac), if m.semi_token.is_some() { ";" } else { "" }),
        Stmt::Item(_) => "<<item>>".to_string(),
    }
}

fn find_fn<'a>(items: &'a [syn::Item], name: &str) -> Option<&'a syn::ItemFn> {
    for it in items {
        match it {
            syn::Item::Fn(f) if f.sig.ident == name => return Some(f),
            syn::Item::Mod(m) => {
                if let Some((_, inner)) = &m.content {
                    if let Some(f) = find_fn(inner, name) {
                        return Some(f);
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn main() -> ExitCode {
    let argv: Vec<String> = std::env::args().collect();
    if argv.len() != 3 {
        eprintln!("usage: rs-ast <log> <crate-src-dir>");
        return ExitCode::from(2);
    }
    let log = std::fs::read_to_string(&argv[1]).expect("cannot read the log");
    let root = std::path::Path::new(&argv[2]);
    let mut files: HashMap<String, syn::File> = HashMap::new();
    let (mut checked, mut bad) = (0usize, 0usize);
    for line in log.lines() {
        let cols: Vec<&str> = line.split('\t').collect();
        if cols.len() < 7 || cols[3] != "accepted" {
            continue;
        }
        let (file, want) = (cols[1], cols[6]);
        let rel = file.strip_prefix("src/").unwrap_or(file);
        if !files.contains_key(rel) {
            let text = std::fs::read_to_string(root.join(rel))
                .unwrap_or_else(|e| panic!("cannot read {}: {}", rel, e));
            let parsed = syn::parse_file(&text).unwrap_or_else(|e| panic!("{} does not parse: {}", rel, e));
            files.insert(rel.to_string(), parsed);
        }
        let parsed = &files[rel];
        let ident = cols[5];
        let Some(f) = find_fn(&parsed.items, ident) else {
            println!("MISSING {} in {}", ident, file);
            bad += 1;
            continue;
        };
        let got = block_stmts(&f.block.stmts);
        checked += 1;
        if got != want {
            bad += 1;
            if bad <= 20 {
                println!("DIFFERENT {} in {}\n  syn:  {}\n  tree: {}", ident, file, got, want);
            }
        }
    }
    println!("rs-ast: {} function bodies parsed back and compared, {} differ", checked, bad);
    if bad == 0 && checked > 0 { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
