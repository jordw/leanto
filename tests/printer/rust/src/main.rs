//! What leanto's Rust printer writes (../../Rust.lean), against `syn`: each text, a block or a whole file, has to be read as the tree that
//! it was written from. Parentheses are no part of a tree. Whatever this has no JSON for is a difference, never left out.
//!
//!     printer-rust <part> < <lines>
//!
//! A line is `{"id", "kind": "block" | "file", "text", "tree", "expect", "why"?}`. `expect`: "same"; "file", the file is refused, for `why`;
//! "known", a fault of the printer's that is listed, which has to be there still; "unexpected" fails. A line with "fault" is what the printer
//! with that fault writes: every fault has to make some line differ, but for those that the first line says are harmless.
//! `printer-rust show < <texts as JSON strings>` prints what is read.
//!
//! Where `syn` takes what `rustc` refuses, this refuses it too: a quote, a tab or a line's end as it is in a character, `gen` as a name, a
//! keyword as a lifetime, `mut self` as a pattern, `...` in an expression, and `self` or `crate` after the start of a path. That there is no
//! more of that in these trees, every text that is expected to be read is given to `rustc` too.

use quote::ToTokens;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::io::BufRead;
use syn::parse::{Parse, ParseStream, Parser};
use syn::punctuated::Punctuated;
use syn::{Attribute, BinOp, Block, Expr, Fields, FnArg, GenericArgument, GenericParam, Item, Lit, Member, Pat, PathArguments, ReturnType,
    Stmt, Token, Type, TypeParamBound, UnOp, UseTree, Visibility};

/// What there is no JSON for: the tokens.
struct Other(String);
type Got = Result<Value, Other>;
fn other<T>(e: impl ToTokens) -> Result<T, Other> {
    Err(Other(e.to_token_stream().to_string()))
}
fn need(ok: bool, e: impl ToTokens) -> Result<(), Other> {
    if ok { Ok(()) } else { other(e) }
}
fn all<'a, T: 'a>(xs: impl IntoIterator<Item = &'a T>, f: impl Fn(&'a T) -> Got) -> Got {
    Ok(Value::Array(xs.into_iter().map(f).collect::<Result<_, _>>()?))
}
fn maybe<T>(x: Option<T>, f: impl FnOnce(T) -> Got) -> Got {
    x.map_or(Ok(Value::Null), f)
}

/// `self` and `crate` can only be the start of a path.
fn in_order(p: &syn::Path) -> Result<(), Other> {
    need(p.segments.iter().skip(1).all(|s| s.ident != "self" && s.ident != "crate"), p)
}

/// A path with no arguments anywhere, as its names.
fn words(p: &syn::Path) -> Got {
    need(p.leading_colon.is_none() && p.segments.iter().all(|s| s.arguments.is_none()), p)?;
    in_order(p)?;
    Ok(p.segments.iter().map(|s| s.ident.to_string()).collect())
}

/// A lifetime's name: no word of the language but `static`.
fn life(l: &syn::Lifetime) -> Got {
    let name = l.ident.to_string();
    let word = ["as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern", "false", "fn", "for", "gen", "if",
        "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self", "struct", "super", "trait", "true", "type",
        "unsafe", "use", "where", "while", "abstract", "become", "box", "do", "final", "macro", "override", "priv", "try", "typeof", "unsized",
        "virtual", "yield", "Self"];
    need(!word.contains(&name.as_str()), l)?;
    Ok(Value::String(name))
}

fn arg(a: &GenericArgument) -> Got {
    Ok(match a {
        GenericArgument::Lifetime(l) => json!(["life", life(l)?]),
        GenericArgument::Type(t) => ty(t)?,
        GenericArgument::AssocType(b) if b.generics.is_none() => json!(["bind", b.ident.to_string(), ty(&b.ty)?]),
        _ => return other(a),
    })
}

/// A path as a type or a bound: only its last name can have arguments.
fn applied(p: &syn::Path) -> Got {
    need(p.leading_colon.is_none() && !p.segments.is_empty(), p)?;
    in_order(p)?;
    let n = p.segments.len();
    let mut names = vec![];
    let mut args = json!([]);
    for (i, s) in p.segments.iter().enumerate() {
        names.push(s.ident.to_string());
        match &s.arguments {
            PathArguments::None => {}
            PathArguments::AngleBracketed(a) if i == n - 1 && a.colon2_token.is_none() && !a.args.is_empty() => args = all(&a.args, arg)?,
            _ => return other(p),
        }
    }
    Ok(json!(["app", names, args]))
}

/// `dyn Fn(as) -> r`.
fn dyn_fn(t: &Type) -> Option<(Vec<&Type>, &Type)> {
    let Type::TraitObject(o) = t else { return None };
    if o.dyn_token.is_none() || o.bounds.len() != 1 {
        return None;
    }
    let Some(TypeParamBound::Trait(b)) = o.bounds.first() else { return None };
    if b.paren_token.is_some() || !matches!(b.modifier, syn::TraitBoundModifier::None) || b.lifetimes.is_some() || b.path.segments.len() != 1 {
        return None;
    }
    let s = &b.path.segments[0];
    let PathArguments::Parenthesized(p) = &s.arguments else { return None };
    let ReturnType::Type(_, r) = &p.output else { return None };
    if s.ident != "Fn" {
        return None;
    }
    Some((p.inputs.iter().collect(), r))
}

fn ty(t: &Type) -> Got {
    Ok(match t {
        Type::Paren(x) => ty(&x.elem)?,
        Type::Group(x) => ty(&x.elem)?,
        Type::Path(x) if x.qself.is_none() => applied(&x.path)?,
        Type::Reference(r) => match dyn_fn(&r.elem) {
            Some((ps, result)) if r.lifetime.is_none() && r.mutability.is_none() => json!(["dynFn", all(ps, ty)?, ty(result)?]),
            _ => json!(["ref", maybe(r.lifetime.as_ref(), life)?, r.mutability.is_some(), ty(&r.elem)?]),
        },
        Type::Tuple(x) => json!(["tup", all(&x.elems, ty)?]),
        Type::Slice(x) => json!(["slice", ty(&x.elem)?]),
        _ => return other(t),
    })
}

fn member(m: &Member) -> String {
    match m {
        Member::Named(n) => n.to_string(),
        Member::Unnamed(i) => i.index.to_string(),
    }
}

fn pat(p: &Pat) -> Got {
    Ok(match p {
        Pat::Paren(x) if x.attrs.is_empty() => pat(&x.pat)?,
        Pat::Wild(x) if x.attrs.is_empty() => json!(["_"]),
        Pat::Ident(x) if x.attrs.is_empty() && x.by_ref.is_none() && x.subpat.is_none() && (x.mutability.is_none() || x.ident != "self") => {
            json!(["bind", x.mutability.is_some(), x.ident.to_string()])
        }
        // (`true` is a literal to `syn`, and a path of one name to the tree, which is what a name is too)
        Pat::Lit(x) if x.attrs.is_empty() => match &x.lit {
            Lit::Bool(b) => json!(["bind", false, b.value.to_string()]),
            _ => return other(p),
        },
        Pat::Path(x) if x.attrs.is_empty() && x.qself.is_none() => {
            let w = words(&x.path)?;
            if w.as_array().is_some_and(|w| w.len() == 1) { json!(["bind", false, w[0]]) } else { json!(["path", w]) }
        }
        Pat::TupleStruct(x) if x.attrs.is_empty() && x.qself.is_none() => json!(["con", words(&x.path)?, all(&x.elems, pat)?]),
        Pat::Struct(x) if x.attrs.is_empty() && x.qself.is_none() => {
            let mut fs = vec![];
            for f in &x.fields {
                need(f.attrs.is_empty(), p)?;
                fs.push(json!([member(&f.member), pat(&f.pat)?]));
            }
            if let Some(r) = &x.rest {
                need(r.attrs.is_empty(), p)?;
            }
            json!(["pstruct", words(&x.path)?, fs, x.rest.is_some()])
        }
        Pat::Tuple(x) if x.attrs.is_empty() => json!(["ptup", all(&x.elems, pat)?]),
        _ => return other(p),
    })
}

fn pats(p: &Pat) -> Got {
    match p {
        Pat::Or(o) if o.leading_vert.is_none() && o.attrs.is_empty() => all(&o.cases, pat),
        Pat::Or(_) => other(p),
        _ => Ok(json!([pat(p)?])),
    }
}

/// `matches!(e, p | q)`.
struct Matches(Expr, Pat);
impl Parse for Matches {
    fn parse(s: ParseStream) -> syn::Result<Self> {
        let e = s.parse()?;
        s.parse::<Token![,]>()?;
        Ok(Matches(e, Pat::parse_multi_with_leading_vert(s)?))
    }
}

fn mac(m: &syn::Macro) -> Got {
    let name = words(&m.path)?;
    let paren = matches!(m.delimiter, syn::MacroDelimiter::Paren(_));
    let bracket = matches!(m.delimiter, syn::MacroDelimiter::Bracket(_));
    if name == json!(["unreachable"]) && paren && m.tokens.is_empty() {
        return Ok(json!(["unreachable"]));
    }
    if name == json!(["vec"]) && bracket {
        let es = Punctuated::<Expr, Token![,]>::parse_terminated.parse2(m.tokens.clone()).or_else(|_| other(m))?;
        need(!es.trailing_punct(), m)?;
        return Ok(json!(["vec", all(&es, expr)?]));
    }
    if name == json!(["matches"]) && paren {
        let Matches(e, p) = syn::parse2(m.tokens.clone()).or_else(|_| other(m))?;
        return Ok(json!(["matches", expr(&e)?, pats(&p)?]));
    }
    other(m)
}

fn op(o: &BinOp) -> Option<&'static str> {
    Some(match o {
        BinOp::Add(_) => "+",
        BinOp::Sub(_) => "-",
        BinOp::Mul(_) => "*",
        BinOp::Div(_) => "/",
        BinOp::Rem(_) => "%",
        BinOp::And(_) => "&&",
        BinOp::Or(_) => "||",
        BinOp::BitXor(_) => "^",
        BinOp::BitAnd(_) => "&",
        BinOp::BitOr(_) => "|",
        BinOp::Shl(_) => "<<",
        BinOp::Shr(_) => ">>",
        BinOp::Eq(_) => "==",
        BinOp::Lt(_) => "<",
        BinOp::Le(_) => "<=",
        BinOp::Ne(_) => "!=",
        BinOp::Ge(_) => ">=",
        BinOp::Gt(_) => ">",
        _ => return None,
    })
}
fn assigning(o: &BinOp) -> Option<&'static str> {
    Some(match o {
        BinOp::AddAssign(_) => "+",
        BinOp::SubAssign(_) => "-",
        BinOp::MulAssign(_) => "*",
        BinOp::DivAssign(_) => "/",
        BinOp::RemAssign(_) => "%",
        BinOp::BitXorAssign(_) => "^",
        BinOp::BitAndAssign(_) => "&",
        BinOp::BitOrAssign(_) => "|",
        BinOp::ShlAssign(_) => "<<",
        BinOp::ShrAssign(_) => ">>",
        _ => return None,
    })
}

/// A condition's parts: what `&&` without parentheses is between.
fn conditions(e: &Expr, out: &mut Vec<Value>) -> Result<(), Other> {
    match e {
        Expr::Binary(b) if matches!(b.op, BinOp::And(_)) && b.attrs.is_empty() => {
            conditions(&b.left, out)?;
            conditions(&b.right, out)?;
        }
        Expr::Let(l) if l.attrs.is_empty() => out.push(json!(["isP", pat(&l.pat)?, expr(&l.expr)?])),
        _ => out.push(json!(["is", expr(e)?])),
    }
    Ok(())
}
fn condition(e: &Expr) -> Got {
    let mut out = vec![];
    conditions(e, &mut out)?;
    Ok(Value::Array(out))
}

fn expr(e: &Expr) -> Got {
    Ok(match e {
        Expr::Paren(x) if x.attrs.is_empty() => expr(&x.expr)?,
        Expr::Group(x) if x.attrs.is_empty() => expr(&x.expr)?,
        Expr::Path(x) if x.attrs.is_empty() => match &x.qself {
            None => json!(["path", words(&x.path)?]),
            Some(q) => {
                need(q.position == 0 && q.as_token.is_none() && x.path.segments.len() == 1 && x.path.segments[0].arguments.is_none(), e)?;
                json!(["of", ty(&q.ty)?, x.path.segments[0].ident.to_string()])
            }
        },
        Expr::Lit(x) if x.attrs.is_empty() => match &x.lit {
            Lit::Int(i) => {
                // (the digits as they are written: no other base, no `_`)
                need(i.to_string() == format!("{}{}", i.base10_digits(), i.suffix()), e)?;
                json!(["int", i.base10_digits(), i.suffix()])
            }
            Lit::Char(c) if c.suffix().is_empty() && !matches!(c.token().to_string().chars().nth(1), Some('\'' | '\t' | '\n' | '\r')) => {
                json!(["chr", c.value() as u32])
            }
            Lit::Str(s) if s.suffix().is_empty() && s.token().to_string().starts_with('"') => json!(["str", s.value()]),
            Lit::Bool(b) => json!(["path", [b.value.to_string()]]),
            _ => return other(e),
        },
        Expr::Unary(x) if x.attrs.is_empty() => {
            let o = match x.op {
                UnOp::Deref(_) => "*",
                UnOp::Not(_) => "!",
                UnOp::Neg(_) => "-",
                _ => return other(e),
            };
            json!(["un", o, expr(&x.expr)?])
        }
        Expr::Reference(x) if x.attrs.is_empty() => json!(["un", if x.mutability.is_some() { "&mut" } else { "&" }, expr(&x.expr)?]),
        Expr::Binary(x) if x.attrs.is_empty() => match op(&x.op) {
            Some(o) => json!(["bin", o, expr(&x.left)?, expr(&x.right)?]),
            None => return other(e),
        },
        Expr::Cast(x) if x.attrs.is_empty() => json!(["cast", expr(&x.expr)?, ty(&x.ty)?]),
        Expr::Call(x) if x.attrs.is_empty() => json!(["call", expr(&x.func)?, all(&x.args, expr)?]),
        Expr::MethodCall(x) if x.attrs.is_empty() => {
            let ts = match &x.turbofish {
                Some(t) => {
                    need(!t.args.is_empty(), e)?;
                    all(&t.args, arg)?
                }
                None => json!([]),
            };
            json!(["method", expr(&x.receiver)?, x.method.to_string(), ts, all(&x.args, expr)?])
        }
        Expr::Field(x) if x.attrs.is_empty() => json!(["field", expr(&x.base)?, member(&x.member)]),
        Expr::Index(x) if x.attrs.is_empty() => json!(["index", expr(&x.expr)?, expr(&x.index)?]),
        Expr::Range(x) if x.attrs.is_empty() && matches!(x.limits, syn::RangeLimits::HalfOpen(_)) => {
            json!(["range", maybe(x.start.as_deref(), expr)?, maybe(x.end.as_deref(), expr)?])
        }
        Expr::Tuple(x) if x.attrs.is_empty() => json!(["tup", all(&x.elems, expr)?]),
        Expr::Struct(x) if x.attrs.is_empty() && x.qself.is_none() => {
            let mut fs = vec![];
            for f in &x.fields {
                need(f.attrs.is_empty(), e)?;
                fs.push(json!([member(&f.member), expr(&f.expr)?]));
            }
            // (`..` with nothing after it is no base)
            need(x.dot2_token.is_some() == x.rest.is_some(), e)?;
            json!(["struct", words(&x.path)?, fs, maybe(x.rest.as_deref(), expr)?])
        }
        Expr::Array(x) if x.attrs.is_empty() => json!(["arr", all(&x.elems, expr)?]),
        Expr::Macro(x) if x.attrs.is_empty() => mac(&x.mac)?,
        Expr::Closure(c) if c.attrs.is_empty() && c.lifetimes.is_none() && c.constness.is_none() && c.movability.is_none() && c.asyncness.is_none()
            && c.capture.is_none() && matches!(c.output, ReturnType::Default) => json!(["closure", all(&c.inputs, pat)?, expr(&c.body)?]),
        Expr::If(x) if x.attrs.is_empty() => {
            let no = match &x.else_branch {
                None => Value::Null,
                Some((_, b)) => match &**b {
                    Expr::Block(b) if b.attrs.is_empty() && b.label.is_none() => block(&b.block)?,
                    b @ Expr::If(_) => json!(["block", [], expr(b)?]),
                    _ => return other(e),
                },
            };
            json!(["if", condition(&x.cond)?, block(&x.then_branch)?, no])
        }
        Expr::Match(x) if x.attrs.is_empty() => {
            let mut arms = vec![];
            for a in &x.arms {
                need(a.attrs.is_empty(), e)?;
                let guard = maybe(a.guard.as_ref(), |(_, g)| expr(g))?;
                arms.push(json!([pats(&a.pat)?, guard, expr(&a.body)?]));
            }
            json!(["match", expr(&x.expr)?, arms])
        }
        Expr::Block(x) if x.attrs.is_empty() && x.label.is_none() => block(&x.block)?,
        Expr::Return(x) if x.attrs.is_empty() => json!(["return", maybe(x.expr.as_deref(), expr)?]),
        Expr::Continue(x) if x.attrs.is_empty() && x.label.is_none() => json!(["continue"]),
        Expr::Try(x) if x.attrs.is_empty() => json!(["ask", expr(&x.expr)?]),
        _ => return other(e),
    })
}

/// Whether a statement ends at its `}`, with no `;`.
fn blocklike(e: &Expr) -> bool {
    matches!(e, Expr::If(_) | Expr::Match(_) | Expr::Block(_) | Expr::While(_) | Expr::Loop(_))
}

/// `["block", statements, its value | null]`.
fn block(b: &Block) -> Got {
    let mut ss = vec![];
    let mut last = Value::Null;
    for (i, s) in b.stmts.iter().enumerate() {
        let end = i == b.stmts.len() - 1;
        match s {
            Stmt::Local(l) => {
                need(l.attrs.is_empty(), s)?;
                let (p, t) = match &l.pat {
                    Pat::Type(x) if x.attrs.is_empty() => (pat(&x.pat)?, ty(&x.ty)?),
                    p => (pat(p)?, Value::Null),
                };
                ss.push(match &l.init {
                    None => json!(["let", p, t, null]),
                    Some(i) => match &i.diverge {
                        None => json!(["let", p, t, expr(&i.expr)?]),
                        Some((_, d)) => match &**d {
                            Expr::Block(x) if x.attrs.is_empty() && x.label.is_none() && t.is_null() => json!(["letElse", p, expr(&i.expr)?, block(&x.block)?]),
                            _ => return other(s),
                        },
                    },
                });
            }
            Stmt::Macro(m) => {
                need(m.attrs.is_empty(), s)?;
                let e = mac(&m.mac)?;
                if m.semi_token.is_some() {
                    ss.push(json!(["run", e]));
                } else {
                    need(end, s)?;
                    last = e;
                }
            }
            Stmt::Expr(e, semi) => match (e, semi) {
                (Expr::While(w), None) if w.attrs.is_empty() && w.label.is_none() => ss.push(json!(["while", condition(&w.cond)?, block(&w.body)?])),
                (Expr::Loop(l), None) if l.attrs.is_empty() && l.label.is_none() => ss.push(json!(["loop", block(&l.body)?])),
                (Expr::Assign(a), Some(_)) if a.attrs.is_empty() => ss.push(json!(["set", expr(&a.left)?, expr(&a.right)?])),
                (Expr::Binary(a), Some(_)) if a.attrs.is_empty() && assigning(&a.op).is_some() => {
                    ss.push(json!(["setOp", assigning(&a.op), expr(&a.left)?, expr(&a.right)?]))
                }
                (_, None) if end => last = expr(e)?,
                (_, None) if blocklike(e) => ss.push(json!(["run", expr(e)?])),
                // (the printer writes no `;` after what ends in a block)
                (_, Some(_)) if !blocklike(e) => ss.push(json!(["run", expr(e)?])),
                _ => return other(s),
            },
            _ => return other(s),
        }
    }
    Ok(json!(["block", ss, last]))
}

/* Items */

/// The doc comments, the derived traits and the lints that are allowed, in the order that they are written.
fn attrs(a: &[Attribute]) -> Result<(Vec<String>, Vec<String>, Vec<String>), Other> {
    let (mut doc, mut derive, mut allow) = (vec![], vec![], vec![]);
    for a in a {
        need(matches!(a.style, syn::AttrStyle::Outer), a)?;
        if a.path().is_ident("doc") {
            let syn::Meta::NameValue(v) = &a.meta else { return other(a) };
            let Expr::Lit(syn::ExprLit { lit: Lit::Str(s), .. }) = &v.value else { return other(a) };
            need(derive.is_empty() && allow.is_empty(), a)?;
            let s = s.value();
            // (a space is between `///` and what it says, unless it says nothing)
            match s.strip_prefix(' ') {
                Some(t) if !t.is_empty() => doc.push(t.to_string()),
                _ => {
                    need(s.is_empty(), a)?;
                    doc.push(s)
                }
            }
        } else {
            let to = if a.path().is_ident("derive") { &mut derive } else if a.path().is_ident("allow") { &mut allow } else { return other(a) };
            need(to.is_empty(), a)?;
            let paths = a.parse_args_with(Punctuated::<syn::Path, Token![,]>::parse_terminated).or_else(|_| other(a))?;
            for p in &paths {
                to.push(words(p)?.as_array().unwrap().iter().map(|s| s.as_str().unwrap()).collect::<Vec<_>>().join("::"));
            }
        }
    }
    Ok((doc, derive, allow))
}
fn public(v: &Visibility) -> Result<bool, Other> {
    match v {
        Visibility::Public(_) => Ok(true),
        Visibility::Inherited => Ok(false),
        _ => other(v),
    }
}
fn bound(b: &TypeParamBound) -> Got {
    match b {
        TypeParamBound::Trait(t) if t.paren_token.is_none() && matches!(t.modifier, syn::TraitBoundModifier::None) && t.lifetimes.is_none() => applied(&t.path),
        TypeParamBound::Lifetime(l) => Ok(json!(["life", l.ident.to_string()])),
        _ => other(b),
    }
}
fn generics(g: &syn::Generics) -> Got {
    need(g.where_clause.is_none(), g)?;
    all(&g.params, |p| {
        Ok(match p {
            GenericParam::Lifetime(l) if l.attrs.is_empty() => {
                json!([format!("'{}", l.lifetime.ident), l.bounds.iter().map(|b| json!(["life", b.ident.to_string()])).collect::<Vec<_>>()])
            }
            GenericParam::Type(t) if t.attrs.is_empty() && t.default.is_none() => json!([t.ident.to_string(), all(&t.bounds, bound)?]),
            _ => return other(p),
        })
    })
}
fn fields(f: &Fields) -> Got {
    Ok(match f {
        Fields::Unit => json!(["none"]),
        Fields::Named(n) => {
            let mut fs = vec![];
            for f in &n.named {
                let (doc, derive, allow) = attrs(&f.attrs)?;
                need(derive.is_empty() && allow.is_empty() && matches!(f.mutability, syn::FieldMutability::None), f)?;
                fs.push(json!([doc, public(&f.vis)?, f.ident.as_ref().unwrap().to_string(), ty(&f.ty)?]));
            }
            json!(["named", fs])
        }
        Fields::Unnamed(u) => {
            let mut ts = vec![];
            for f in &u.unnamed {
                need(f.attrs.is_empty() && !public(&f.vis)?, f)?;
                ts.push(ty(&f.ty)?);
            }
            json!(["tuple", ts])
        }
    })
}
fn function(a: &[Attribute], vis: &Visibility, s: &syn::Signature, body: &Block) -> Got {
    let (doc, derive, allow) = attrs(a)?;
    need(derive.is_empty() && s.asyncness.is_none() && s.unsafety.is_none() && s.abi.is_none() && s.variadic.is_none(), s)?;
    let mut own = "no";
    let mut ps = vec![];
    for (i, p) in s.inputs.iter().enumerate() {
        match p {
            FnArg::Receiver(r) => {
                need(i == 0 && r.attrs.is_empty() && r.colon_token.is_none(), s)?;
                own = match (&r.reference, r.mutability.is_some()) {
                    (None, false) => "self",
                    (None, true) => "mut self",
                    (Some((_, None)), false) => "&self",
                    (Some((_, None)), true) => "&mut self",
                    _ => return other(s),
                };
            }
            FnArg::Typed(t) => {
                need(t.attrs.is_empty(), s)?;
                ps.push(json!([pat(&t.pat)?, ty(&t.ty)?]));
            }
        }
    }
    let ret = match &s.output {
        ReturnType::Default => Value::Null,
        ReturnType::Type(_, t) => ty(t)?,
    };
    Ok(json!(["fn", doc, allow, public(vis)?, s.constness.is_some(), s.ident.to_string(), generics(&s.generics)?, own, ps, ret, block(body)?]))
}
fn used(t: &UseTree, path: &mut Vec<String>) -> Result<Vec<String>, Other> {
    Ok(match t {
        UseTree::Path(p) => {
            path.push(p.ident.to_string());
            used(&p.tree, path)?
        }
        UseTree::Name(n) => {
            path.push(n.ident.to_string());
            vec![]
        }
        UseTree::Group(g) => {
            need(!g.items.is_empty(), t)?;
            g.items.iter().map(|t| match t {
                UseTree::Name(n) => Ok(n.ident.to_string()),
                _ => other(t),
            }).collect::<Result<_, _>>()?
        }
        _ => return other(t),
    })
}
fn item(i: &Item) -> Got {
    Ok(match i {
        Item::Use(u) => {
            need(u.attrs.is_empty() && u.leading_colon.is_none(), i)?;
            let mut path = vec![];
            let names = used(&u.tree, &mut path)?;
            json!(["use", public(&u.vis)?, path, names])
        }
        Item::Struct(s) => {
            let (doc, derive, allow) = attrs(&s.attrs)?;
            json!(["struct", doc, derive, allow, public(&s.vis)?, s.ident.to_string(), generics(&s.generics)?, fields(&s.fields)?])
        }
        Item::Enum(e) => {
            let (doc, derive, allow) = attrs(&e.attrs)?;
            let mut cs = vec![];
            for v in &e.variants {
                let (d, x, y) = attrs(&v.attrs)?;
                need(x.is_empty() && y.is_empty() && v.discriminant.is_none(), i)?;
                cs.push(json!([d, v.ident.to_string(), fields(&v.fields)?]));
            }
            json!(["enum", doc, derive, allow, public(&e.vis)?, e.ident.to_string(), generics(&e.generics)?, cs])
        }
        Item::Fn(f) => function(&f.attrs, &f.vis, &f.sig, &f.block)?,
        Item::Impl(m) => {
            let (doc, derive, allow) = attrs(&m.attrs)?;
            need(derive.is_empty() && m.defaultness.is_none() && m.unsafety.is_none(), i)?;
            let tr = maybe(m.trait_.as_ref(), |(bang, p, _)| {
                need(bang.is_none(), i)?;
                applied(p)
            })?;
            let (mut types, mut consts, mut fns) = (vec![], vec![], vec![]);
            for x in &m.items {
                match x {
                    syn::ImplItem::Type(t) => {
                        need(t.attrs.is_empty() && t.defaultness.is_none() && t.generics.params.is_empty() && consts.is_empty() && fns.is_empty() && !public(&t.vis)?, x)?;
                        types.push(json!([t.ident.to_string(), ty(&t.ty)?]));
                    }
                    syn::ImplItem::Const(c) => {
                        need(c.attrs.is_empty() && c.defaultness.is_none() && c.generics.params.is_empty() && fns.is_empty() && public(&c.vis)?, x)?;
                        consts.push(json!([c.ident.to_string(), ty(&c.ty)?, expr(&c.expr)?]));
                    }
                    syn::ImplItem::Fn(f) => {
                        need(f.defaultness.is_none(), x)?;
                        fns.push(function(&f.attrs, &f.vis, &f.sig, &f.block)?);
                    }
                    _ => return other(x),
                }
            }
            json!(["impl", doc, allow, generics(&m.generics)?, tr, ty(&m.self_ty)?, types, consts, fns])
        }
        _ => return other(i),
    })
}

/// Whether `gen`, which Rust 2024 reserves, is among the words.
fn reserved(t: proc_macro2::TokenStream) -> bool {
    t.into_iter().any(|t| match t {
        proc_macro2::TokenTree::Ident(i) => i == "gen",
        proc_macro2::TokenTree::Group(g) => reserved(g.stream()),
        _ => false,
    })
}

/// Whether three dots are written together, which `rustc` reads as `...`.
fn dots(t: proc_macro2::TokenStream) -> bool {
    let mut run = 0;
    t.into_iter().any(|t| match t {
        proc_macro2::TokenTree::Punct(p) if p.as_char() == '.' => {
            run += 1;
            let three = run == 3;
            if p.spacing() == proc_macro2::Spacing::Alone {
                run = 0;
            }
            three
        }
        proc_macro2::TokenTree::Group(g) => {
            run = 0;
            dots(g.stream())
        }
        _ => {
            run = 0;
            false
        }
    })
}

fn parsed(kind: &str, text: &str) -> Result<Value, String> {
    if let Ok(t) = text.parse::<proc_macro2::TokenStream>() {
        if reserved(t.clone()) {
            return Err("`gen` is a reserved word".into());
        }
        if dots(t) {
            return Err("`...` is one token to rustc".into());
        }
    }
    let got = match kind {
        "block" => block(&syn::parse_str::<Block>(text).map_err(|e| format!("syn: {e}"))?),
        "file" => {
            let f = syn::parse_file(text).map_err(|e| format!("syn: {e}"))?;
            if f.shebang.is_some() || !f.attrs.is_empty() {
                return Err("a shebang, or an attribute of the file".into());
            }
            all(&f.items, item)
        }
        _ => return Err(format!("no kind {kind}")),
    };
    got.map_err(|Other(t)| format!("nothing of the tree's is {t}"))
}

/// Why the tree isn't what `syn` reads in the text.
fn differs(line: &Value) -> Option<String> {
    let text = line["text"].as_str().unwrap();
    match parsed(line["kind"].as_str().unwrap(), text) {
        Err(e) => Some(e),
        Ok(got) if got != line["tree"] => Some(format!("another tree\n the tree {}\n syn reads {got}", line["tree"])),
        Ok(_) => None,
    }
}

/// Each text as the body of a function, or a file as a module's, through `rustc`'s parser: what it says of the first that it refuses.
/// (Every item is under `cfg(any())`, which is read and then left out, so that no name has to mean anything.)
fn rustc_reads(texts: &[(String, String, bool)]) -> Result<(), String> {
    let mut source = String::new();
    let mut starts = vec![];
    let mut line = 1;
    for (n, (id, text, file)) in texts.iter().enumerate() {
        starts.push((line, id));
        let from = source.len();
        source += "#[cfg(any())]\n";
        source += &if *file { format!("mod c{n} {{\n{text}\n}}\n") } else { format!("fn c{n}() {text}\n") };
        line += source[from..].matches('\n').count();
    }
    let dir = std::env::temp_dir().join(format!("printer-rust-{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let path = dir.join("texts.rs");
    std::fs::write(&path, &source).map_err(|e| e.to_string())?;
    let out = std::process::Command::new("rustc").args(["--edition", "2024", "--crate-type", "lib", "--emit", "metadata", "-o"])
        .arg(dir.join("texts.rmeta")).arg(&path).output();
    let _ = std::fs::remove_dir_all(&dir);
    let out = out.map_err(|e| format!("rustc: {e}"))?;
    if out.status.success() {
        return Ok(());
    }
    let err = String::from_utf8_lossy(&out.stderr);
    let row = err.split("texts.rs:").nth(1).and_then(|s| s.split(':').next()).and_then(|s| s.parse::<usize>().ok());
    let of = row.and_then(|row| starts.iter().rev().find(|(s, _)| *s <= row)).map(|(_, id)| id.as_str()).unwrap_or("?");
    Err(format!("rustc's parser refuses {of}:\n{}", cut(&err)))
}

fn cut(s: &str) -> String {
    s.chars().take(1200).collect()
}

fn main() {
    let part = std::env::args().nth(1).unwrap_or_default();
    let input = std::io::stdin().lock();
    if part == "show" {
        for l in input.lines() {
            let text: String = serde_json::from_str(&l.unwrap()).unwrap();
            let got = parsed("block", &text).or_else(|e| parsed("file", &text).map_err(|_| e));
            match got {
                Ok(v) => println!("{text:?}\n  {v}"),
                Err(e) => println!("{text:?}\n  {e}"),
            }
        }
        return;
    }
    let (mut count, mut failed, mut end) = (0u64, 0u64, None);
    let mut expected: BTreeMap<String, u64> = BTreeMap::new();
    let mut why: BTreeMap<String, u64> = BTreeMap::new();
    let mut texts = vec![];
    let mut known: BTreeMap<String, u64> = BTreeMap::new();
    let (mut faults, mut harmless, mut found) = (vec![], serde_json::Map::new(), BTreeSet::new());
    let fail = |failed: &mut u64, s: String| {
        *failed += 1;
        if *failed <= 12 {
            eprintln!("{}", cut(&s));
        }
    };
    for l in input.lines() {
        let line: Value = match serde_json::from_str(&l.unwrap()) {
            Ok(v) => v,
            Err(e) => {
                fail(&mut failed, format!("line {} is no JSON: {e}", count + 1));
                break;
            }
        };
        if let Some(n) = line["end"].as_u64() {
            end = Some(n);
            continue;
        }
        if let Some(f) = line["faults"].as_array() {
            faults = f.iter().map(|f| f.as_str().unwrap().to_string()).collect();
            harmless = line["harmless"].as_object().unwrap().clone();
            continue;
        }
        count += 1;
        let id = line["id"].as_str().unwrap_or("?");
        if let Some(f) = line["fault"].as_str() {
            if !found.contains(f) && differs(&line).is_some() {
                found.insert(f.to_string());
            }
            continue;
        }
        let expect = line["expect"].as_str().unwrap();
        *expected.entry(expect.to_string()).or_default() += 1;
        let text = line["text"].as_str().unwrap_or("");
        match expect {
            "same" => {
                texts.push((id.to_string(), text.to_string(), line["kind"] == "file"));
                if let Some(d) = differs(&line) {
                    fail(&mut failed, format!("{id}: {d}\n{text}"));
                }
            }
            "known" => {
                let k = line["why"].as_str().unwrap().to_string();
                // (what `syn` reads as its tree and `rustc` does not read is wrong too)
                if differs(&line).is_none() && rustc_reads(&[(id.to_string(), text.to_string(), line["kind"] == "file")]).is_ok() {
                    fail(&mut failed, format!("{id}: listed as {k}, and it is read as its tree\n{text}"));
                }
                *known.entry(k).or_default() += 1;
            }
            "file" => *why.entry(line["why"].as_str().unwrap().to_string()).or_default() += 1,
            _ => fail(&mut failed, format!("{id}: {expect}: {}\n{text}", line["why"])),
        }
    }
    if end != Some(count) {
        fail(&mut failed, format!("the trees broke off: {count} lines, and the last says {end:?}"));
    }
    if count == 0 {
        fail(&mut failed, "no trees".to_string());
    }
    if !texts.is_empty() && failed == 0 {
        if let Err(e) = rustc_reads(&texts) {
            fail(&mut failed, e);
        }
    }
    if part == "faults" {
        let mut missed = vec![];
        for f in &faults {
            match (found.contains(f), harmless.contains_key(f)) {
                (false, false) => missed.push(f.clone()),
                (true, true) => fail(&mut failed, format!("the fault \"{f}\" is found, and is listed as harmless")),
                _ => {}
            }
        }
        for f in &missed {
            fail(&mut failed, format!("the fault \"{f}\" is not found"));
        }
        if faults.is_empty() {
            fail(&mut failed, "no faults".to_string());
        }
        println!("printer faults: {} of {} faults found; not found, and harmless: {}; {count} faulty texts",
            found.len(), faults.len(), harmless.keys().cloned().collect::<Vec<_>>().join(", "));
    } else {
        let tally = |m: &BTreeMap<String, u64>| m.iter().map(|(k, n)| format!("{k} {n}")).collect::<Vec<_>>().join(", ");
        println!("printer {part}: {count} trees: {}{}{}; {failed} failures", tally(&expected),
            if known.is_empty() { String::new() } else { format!(" (known: {})", tally(&known)) },
            if why.is_empty() { String::new() } else { format!(" (file: {})", cut(&tally(&why))) });
    }
    if failed > 0 {
        std::process::exit(1);
    }
}
