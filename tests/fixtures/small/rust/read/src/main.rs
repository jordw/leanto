//! leanto's reader of Rust (Leanto/Backend/Rust/RustRead.lean) against `syn`, the parser that Rust's own macros are written with:
//! what both read has to be the same tree. (What only leanto reads isn't Rust, so no program of it exists: leanto doesn't look into types.)
//!
//!     reads <lines of ReadRust.lean> <how many must have been read>
use quote::ToTokens;
use serde_json::{Value, json};
use std::io::BufRead;
use syn::parse::{Parse, ParseStream, Parser};
use syn::{BinOp, Block, Expr, FnArg, Item, Lit, Local, Member, Pat, ReturnType, Stmt, UnOp};

/// What leanto has no tree for.
struct Other(String);
type Got<T> = Result<T, Other>;
fn other<T>(e: impl ToTokens) -> Got<T> {
    Err(Other(e.to_token_stream().to_string()))
}

fn words(p: &syn::Path) -> Got<Value> {
    if p.leading_colon.is_some() || p.segments.iter().any(|s| !s.arguments.is_none()) {
        return other(p);
    }
    Ok(p.segments.iter().map(|s| s.ident.to_string()).collect())
}

fn text(t: impl ToTokens) -> String {
    t.to_token_stream().to_string().split_whitespace().collect()
}

/// `x`, and nothing about how it holds its value.
fn name(p: &Pat) -> Got<String> {
    match p {
        Pat::Ident(x) if x.by_ref.is_none() && x.mutability.is_none() && x.subpat.is_none() && x.attrs.is_empty() => Ok(x.ident.to_string()),
        _ => other(p),
    }
}

/// The name that `let` or an argument gives, which can be `mut`.
fn held(p: &Pat) -> Got<String> {
    match p {
        Pat::Wild(_) => Ok("_".to_string()),
        Pat::Ident(x) if x.by_ref.is_none() && x.subpat.is_none() => Ok(x.ident.to_string()),
        _ => other(p),
    }
}

fn pat(p: &Pat) -> Got<Value> {
    Ok(match p {
        Pat::Wild(_) => json!(["wild"]),
        Pat::Ident(_) => json!(["path", [name(p)?]]),
        Pat::Path(x) if x.qself.is_none() => json!(["path", words(&x.path)?]),
        Pat::TupleStruct(t) if t.qself.is_none() && t.elems.len() == 1 => {
            let x = match &t.elems[0] {
                Pat::Wild(_) => Value::Null,
                x => json!(name(x)?),
            };
            json!(["tuple", words(&t.path)?, x])
        }
        Pat::Struct(s) if s.qself.is_none() => {
            let mut fs = vec![];
            for f in &s.fields {
                let Member::Named(n) = &f.member else { return other(p) };
                let x = if matches!(*f.pat, Pat::Wild(_)) { "_".to_string() } else { name(&f.pat)? };
                fs.push(json!([n.to_string(), x]));
            }
            json!(["struct", words(&s.path)?, fs, s.rest.is_some()])
        }
        // (`true` is a literal here, and a path's name to leanto)
        _ => return other(p),
    })
}

fn pats(p: &Pat) -> Got<Value> {
    match p {
        Pat::Or(o) if o.leading_vert.is_none() => o.cases.iter().map(pat).collect(),
        Pat::Or(_) => other(p),
        _ => Ok(json!([pat(p)?])),
    }
}

/// `matches!(e, p)`.
struct Matches(Expr, Pat);
impl Parse for Matches {
    fn parse(s: ParseStream) -> syn::Result<Self> {
        let e = s.parse()?;
        s.parse::<syn::Token![,]>()?;
        Ok(Matches(e, Pat::parse_multi_with_leading_vert(s)?))
    }
}

fn mac(m: &syn::Macro) -> Got<Value> {
    let paren = matches!(m.delimiter, syn::MacroDelimiter::Paren(_));
    if paren && m.path.is_ident("unreachable") && m.tokens.is_empty() {
        return Ok(json!(["unreachable"]));
    }
    if paren
        && m.path.is_ident("matches")
        && let Ok(Matches(e, p)) = m.parse_body::<Matches>()
    {
        return Ok(json!(["matches", expr(&e)?, pats(&p)?]));
    }
    other(m)
}

fn exprs<'a>(es: impl IntoIterator<Item = &'a Expr>) -> Got<Value> {
    es.into_iter().map(expr).collect()
}

/// What comes after `else`: a block, or an `if` on its own.
fn otherwise(e: &Option<(syn::Token![else], Box<Expr>)>) -> Got<Value> {
    match e.as_ref().map(|(_, e)| &**e) {
        None => Ok(Value::Null),
        Some(Expr::Block(b)) => block(&b.block),
        Some(e) => Ok(json!([[], expr(e)?])),
    }
}

fn expr(e: &Expr) -> Got<Value> {
    Ok(match e {
        Expr::Paren(p) => expr(&p.expr)?,
        Expr::Path(p) if p.qself.is_none() => json!(["path", words(&p.path)?]),
        Expr::Lit(l) => match &l.lit {
            Lit::Bool(b) => json!(["path", [b.value.to_string()]]),
            Lit::Int(n) => json!(["int", n.base10_digits(), n.suffix()]),
            Lit::Char(c) if c.suffix().is_empty() => json!(["chr", (c.value() as u32).to_string()]),
            Lit::Str(s) if s.suffix().is_empty() => json!(["str", s.value()]),
            _ => return other(e),
        },
        Expr::Unary(u) => {
            let o = match u.op {
                UnOp::Deref(_) => "*",
                UnOp::Not(_) => "!",
                UnOp::Neg(_) => "-",
                _ => return other(e),
            };
            json!(["un", o, expr(&u.expr)?])
        }
        Expr::Reference(r) if r.mutability.is_none() => json!(["un", "&", expr(&r.expr)?]),
        Expr::Binary(b) => {
            // (a condition with `let` in it is another thing)
            if [&b.left, &b.right].iter().any(|e| matches!(***e, Expr::Let(_))) {
                return other(e);
            }
            if matches!(b.op, BinOp::AddAssign(_) | BinOp::SubAssign(_)) {
                return other(e);
            }
            json!(["bin", text(b.op), expr(&b.left)?, expr(&b.right)?])
        }
        Expr::Cast(c) => json!(["cast", expr(&c.expr)?, text(&c.ty)]),
        Expr::Call(c) => json!(["call", expr(&c.func)?, exprs(&c.args)?]),
        Expr::MethodCall(m) if m.turbofish.is_none() => json!(["method", expr(&m.receiver)?, m.method.to_string(), exprs(&m.args)?]),
        Expr::Field(f) => json!(["field", expr(&f.base)?, text(&f.member)]),
        Expr::Index(i) => json!(["index", expr(&i.expr)?, expr(&i.index)?]),
        Expr::Tuple(t) => json!(["tuple", exprs(&t.elems)?]),
        Expr::Struct(s) if s.qself.is_none() => {
            let mut fs = vec![];
            for f in &s.fields {
                let Member::Named(n) = &f.member else { return other(e) };
                fs.push(json!([n.to_string(), expr(&f.expr)?]));
            }
            let base = match &s.rest {
                Some(b) => expr(b)?,
                None if s.dot2_token.is_some() => return other(e),
                None => Value::Null,
            };
            json!(["struct", words(&s.path)?, fs, base])
        }
        Expr::Macro(m) => mac(&m.mac)?,
        Expr::If(i) => match &*i.cond {
            Expr::Let(l) => json!(["ifLet", pat(&l.pat)?, expr(&l.expr)?, block(&i.then_branch)?, otherwise(&i.else_branch)?]),
            q => json!(["if", expr(q)?, block(&i.then_branch)?, otherwise(&i.else_branch)?]),
        },
        Expr::Match(m) => {
            let mut arms = vec![];
            for a in &m.arms {
                // (a guard is part of the pattern, and leanto has none)
                arms.push(json!([pats(&a.pat)?, expr(&a.body)?]));
            }
            json!(["match", expr(&m.expr)?, arms])
        }
        Expr::Block(b) if b.label.is_none() => json!(["block", block(&b.block)?]),
        Expr::Return(r) => match &r.expr {
            Some(e) => json!(["return", expr(e)?]),
            None => return other(e),
        },
        Expr::Continue(c) if c.label.is_none() => json!(["continue"]),
        _ => return other(e),
    })
}

fn let_(l: &Local) -> Got<Value> {
    let (p, ty) = match &l.pat {
        Pat::Type(t) => (&*t.pat, text(&t.ty)),
        p => (p, String::new()),
    };
    match &l.init {
        Some(i) if i.diverge.is_some() => {
            let (_, no) = i.diverge.as_ref().unwrap();
            let Expr::Block(no) = &**no else { return other(l) };
            Ok(json!(["letElse", pat(p)?, expr(&i.expr)?, block(&no.block)?]))
        }
        i => {
            let x = held(p)?;
            let e = match i {
                Some(i) => expr(&i.expr)?,
                None => Value::Null,
            };
            Ok(json!(["let", x, ty, e]))
        }
    }
}

/// The statements, and the value that they end with.
fn block(b: &Block) -> Got<Value> {
    let (mut ss, mut last) = (vec![], Value::Null);
    for (i, s) in b.stmts.iter().enumerate() {
        ss.push(match s {
            Stmt::Local(l) => let_(l)?,
            Stmt::Expr(Expr::Assign(a), Some(_)) => {
                let Expr::Path(x) = &*a.left else { return other(a) };
                let Some(x) = x.path.get_ident() else { return other(a) };
                json!(["assign", x.to_string(), expr(&a.right)?])
            }
            Stmt::Expr(e, None) if i + 1 == b.stmts.len() => {
                last = expr(e)?;
                continue;
            }
            Stmt::Expr(e, _) => json!(["run", expr(e)?]),
            Stmt::Macro(m) if m.semi_token.is_some() => json!(["run", mac(&m.mac)?]),
            Stmt::Macro(m) if i + 1 == b.stmts.len() => {
                last = mac(&m.mac)?;
                continue;
            }
            s => return other(s),
        });
    }
    Ok(json!([ss, last]))
}

fn function(f: &syn::ItemFn) -> Got<Value> {
    let s = &f.sig;
    if !f.attrs.is_empty() || !s.generics.params.is_empty() || s.constness.is_some() || matches!(s.output, ReturnType::Default) {
        return other(s);
    }
    let mut ps = vec![];
    for a in &s.inputs {
        let FnArg::Typed(a) = a else { return other(a) };
        ps.push(held(&a.pat)?);
    }
    let (looped, body) = match &f.block.stmts[..] {
        [Stmt::Expr(Expr::Loop(l), None)] if l.label.is_none() => (true, &l.body),
        _ => (false, &*f.block),
    };
    Ok(json!([s.ident.to_string(), ps, looped, block(body)?]))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let least: usize = args[2].parse().unwrap();
    let (mut both, mut only_us, mut only_syn, mut bad) = (0, 0, 0, 0);
    for l in std::io::BufReader::new(std::fs::File::open(&args[1]).unwrap()).lines() {
        let line: Value = serde_json::from_str(&l.unwrap()).unwrap();
        let (src, tree) = (line["text"].as_str().unwrap(), &line["tree"]);
        // (one item, and nothing after it)
        let theirs = Item::parse.parse_str(src);
        if tree.is_null() {
            only_syn += usize::from(theirs.is_ok());
            continue;
        }
        let got = match &theirs {
            Ok(Item::Fn(f)) => match function(f) {
                Ok(t) => t,
                Err(Other(e)) => json!(["other", e]),
            },
            Ok(i) => json!(["other", text(i)]),
            Err(_) => {
                only_us += 1;
                continue;
            }
        };
        if got == *tree {
            both += 1;
        } else {
            bad += 1;
            if bad <= 5 {
                println!("two trees for\n{src}\nleanto {tree}\nsyn    {got}\n");
            }
        }
    }
    println!("syn reads {both} functions as leanto does ({only_syn} only syn reads, {only_us} only leanto, {bad} otherwise)");
    if bad > 0 || both < least {
        std::process::exit(1);
    }
}
