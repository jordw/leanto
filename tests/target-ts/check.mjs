// The round trip of the TypeScript backend's function bodies (proofs-0.8, link 3):
// `node check.mjs <typescript module dir> <dir>` reads every `<file>.ts.ast.json`
// under <dir> (the trees `leanto-target-ts dump` wrote: one per function, each
// printed from its syntax tree) and the printed `<file>.ts` beside it, parses the text with
// TypeScript's own parser (`ts.createSourceFile`) and converts the parse of each
// function body to the same JSON shape (parentheses kept, shorthand properties
// spelled out). The two trees must be equal: what the printer wrote reads back
// as the tree it was written from.
import fs from "node:fs";
import path from "node:path";
import { createRequire } from "node:module";

const require = createRequire(import.meta.url);
const ts = require(path.resolve(process.argv[2]));
const root = process.argv[3];
const K = ts.SyntaxKind;

function fail(msg) { throw new Error(msg); }

function expr(sf, n) {
  switch (n.kind) {
    case K.Identifier: return n.text === "undefined" ? { k: "undef" } : { k: "id", n: n.text };
    case K.BigIntLiteral: return { k: "big", v: n.text.replace(/n$/, "") };
    case K.NumericLiteral: return { k: "num", v: n.text };
    case K.StringLiteral: return { k: "str", v: n.text };
    case K.TrueKeyword: return { k: "bool", v: true };
    case K.FalseKeyword: return { k: "bool", v: false };
    case K.NullKeyword: return { k: "null" };
    case K.ParenthesizedExpression: return { k: "paren", e: expr(sf, n.expression) };
    case K.BinaryExpression: {
      const op = ts.tokenToString(n.operatorToken.kind);
      if (op === "in" && n.left.kind === K.StringLiteral)
        return { k: "in", n: n.left.text, e: expr(sf, n.right) };
      return { k: "bin", op, a: expr(sf, n.left), b: expr(sf, n.right) };
    }
    case K.PrefixUnaryExpression:
      return { k: "un", op: ts.tokenToString(n.operator), a: expr(sf, n.operand) };
    case K.CallExpression:
      return { k: "call", f: expr(sf, n.expression), args: n.arguments.map(a => expr(sf, a)) };
    case K.PropertyAccessExpression:
      return { k: "mem", e: expr(sf, n.expression), p: n.name.text };
    case K.ElementAccessExpression:
      return { k: "idx", e: expr(sf, n.expression), i: expr(sf, n.argumentExpression) };
    case K.ArrayLiteralExpression: return { k: "arr", xs: n.elements.map(a => expr(sf, a)) };
    case K.SpreadElement: return { k: "spread", e: expr(sf, n.expression) };
    case K.NonNullExpression: return { k: "nn", e: expr(sf, n.expression) };
    case K.ConditionalExpression:
      return { k: "cond", c: expr(sf, n.condition), a: expr(sf, n.whenTrue), b: expr(sf, n.whenFalse) };
    case K.ArrowFunction:
      if (n.body.kind === K.Block)
        return { k: "arrowb", ps: n.parameters.map(p => ({ n: p.name.getText(sf), t: p.type.getText(sf) })),
                 r: n.type.getText(sf), b: block(sf, n.body.statements) };
      return { k: "arrow", ps: n.parameters.map(p => ({ n: p.name.getText(sf), t: p.type.getText(sf) })),
               r: n.type.getText(sf), b: expr(sf, n.body) };
    case K.AsExpression:
      return { k: "as", e: expr(sf, n.expression), t: n.type.getText(sf) };
    case K.ObjectLiteralExpression:
      return { k: "obj", props: n.properties.map(p => {
        if (p.kind === K.ShorthandPropertyAssignment) return { n: p.name.text, v: { k: "id", n: p.name.text } };
        if (p.kind === K.PropertyAssignment) return { n: p.name.getText(sf), v: expr(sf, p.initializer) };
        return fail("object member " + ts.SyntaxKind[p.kind]);
      }) };
    default: return fail("expression " + ts.SyntaxKind[n.kind] + ": " + n.getText(sf));
  }
}

// The argument checks of an exported function (`rt.ckNat(x, "x");`) are written
// beside the tree, not from it: a call statement is not in the tree's subset.
const isCheck = s => s.kind === K.ExpressionStatement && s.expression.kind === K.CallExpression;
function block(sf, stmts) { return stmts.filter(s => !isCheck(s)).map(s => stmt(sf, s)); }

function ifs(sf, n) {
  let e = null;
  if (n.elseStatement) {
    e = n.elseStatement.kind === K.IfStatement ? ifs(sf, n.elseStatement)
      : { k: "blk", b: block(sf, n.elseStatement.statements) };
  }
  return { k: "if", c: expr(sf, n.expression), t: block(sf, n.thenStatement.statements), e };
}

function stmt(sf, n) {
  switch (n.kind) {
    case K.VariableStatement: {
      const d = n.declarationList.declarations[0];
      const isConst = (n.declarationList.flags & ts.NodeFlags.Const) !== 0;
      const t = d.type ? d.type.getText(sf) : null;
      return { k: isConst ? "const" : "let", n: d.name.text, t, e: d.initializer ? expr(sf, d.initializer) : null };
    }
    case K.ExpressionStatement: {
      const e = n.expression;
      if (e.kind !== K.BinaryExpression || e.operatorToken.kind !== K.EqualsToken)
        return fail("expression statement " + n.getText(sf));
      if (e.left.kind === K.ArrayLiteralExpression)
        return { k: "assignm", ns: e.left.elements.map(x => x.text), es: e.right.elements.map(x => expr(sf, x)) };
      return { k: "assign", n: e.left.text, e: expr(sf, e.right) };
    }
    case K.ReturnStatement: return { k: "ret", e: expr(sf, n.expression) };
    case K.ContinueStatement: return { k: "cont" };
    case K.BreakStatement: return { k: "brk" };
    case K.WhileStatement: return { k: "while", b: block(sf, n.statement.statements) };
    case K.IfStatement: return ifs(sf, n);
    case K.SwitchStatement: {
      const cases = [], clauses = n.caseBlock.clauses;
      let dflt = null;
      for (const c of clauses) {
        if (c.kind === K.CaseClause)
          cases.push({ l: c.expression.text, b: block(sf, c.statements[0].statements) });
        else if (c.statements.length === 1 && c.statements[0].kind === K.Block)
          dflt = { k: "blk", b: block(sf, c.statements[0].statements) };
        else {
          const r = c.statements[0].expression;
          dflt = { k: "bad", ty: r.arguments[0].text, x: expr(sf, r.arguments[1]) };
        }
      }
      return { k: "switch", d: expr(sf, n.expression), cases, dflt };
    }
    default: return fail("statement " + ts.SyntaxKind[n.kind] + ": " + n.getText(sf));
  }
}

const canon = v => JSON.stringify(v, (_, x) =>
  x && typeof x === "object" && !Array.isArray(x)
    ? Object.fromEntries(Object.entries(x).sort(([a], [b]) => (a < b ? -1 : 1))) : x);

function walk(d) {
  return fs.readdirSync(d, { withFileTypes: true }).flatMap(e =>
    e.isDirectory() ? walk(path.join(d, e.name)) : [path.join(d, e.name)]);
}

// An exported function's body as printed: the translated body inside the
// entry wrapper (Leanto/Backend/TS.lean, docs/limitations.md "Recursion
// depth"): `try { <body> } catch (e) { throw rt.tooDeep(e, "<name>"); }`, no
// finally. The wrapper is checked to be exactly that shape and the body
// inside is compared with the tree; any other body is compared whole.
function entryBody(all) {
  const stmts = all.filter(s => !isCheck(s));
  if (stmts.length !== 1 || stmts[0].kind !== K.TryStatement) return stmts;
  const t = stmts[0], c = t.catchClause;
  if (t.finallyBlock || !c || !c.variableDeclaration || c.block.statements.length !== 1) return stmts;
  const v = c.variableDeclaration.name, th = c.block.statements[0];
  if (v.kind !== K.Identifier || th.kind !== K.ThrowStatement) return stmts;
  const call = th.expression;
  if (call.kind !== K.CallExpression || call.arguments.length !== 2) return stmts;
  const callee = call.expression;
  const ok = callee.kind === K.PropertyAccessExpression && callee.expression.kind === K.Identifier &&
    callee.expression.text === "rt" && callee.name.text === "tooDeep" &&
    call.arguments[0].kind === K.Identifier && call.arguments[0].text === v.text &&
    call.arguments[1].kind === K.StringLiteral;
  return ok ? t.tryBlock.statements : stmts;
}

let files = 0, fns = 0, bad = 0;
for (const f of walk(root).filter(f => f.endsWith(".ts.ast.json")).sort()) {
  const textPath = f.slice(0, -".ast.json".length);
  const text = fs.readFileSync(textPath, "utf8");
  const sf = ts.createSourceFile(textPath, text, ts.ScriptTarget.ES2022, true, ts.ScriptKind.TS);
  if (sf.parseDiagnostics.length) {
    console.error(`${textPath}: the printed text does not parse: ${sf.parseDiagnostics[0].messageText}`);
    bad++; continue;
  }
  files++;
  const decls = new Map();
  for (const s of sf.statements) if (s.kind === K.FunctionDeclaration && s.name) decls.set(s.name.text, s);
  for (const want of JSON.parse(fs.readFileSync(f, "utf8"))) {
    fns++;
    const d = decls.get(want.name);
    let got;
    try {
      if (!d) fail("function not found in the printed text");
      got = block(sf, entryBody(d.body.statements));
    } catch (e) { console.error(`${textPath}: ${want.name}: ${e.message}`); bad++; continue; }
    if (canon(got) !== canon(want.body)) {
      console.error(`${textPath}: ${want.name}: parsed tree differs\n  tree:   ${canon(want.body)}\n  parsed: ${canon(got)}`);
      bad++;
    }
  }
}
console.log(`${files} files, ${fns} functions read back from text: ${bad} differ`);
process.exit(bad === 0 && fns > 0 ? 0 : 1);
