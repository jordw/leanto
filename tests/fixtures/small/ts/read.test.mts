// leanto's reader of TypeScript (Leanto/Backend/TypeScript/TSSyntax.lean) against TypeScript's own parser.
//   node read.test.mts <typescript package> <lines of ReadTS.lean> [<how many must have been read>]
import { createRequire } from "node:module";
import { readFileSync } from "node:fs";
const ts = createRequire(import.meta.url)(process.argv[2]!);
const K = ts.SyntaxKind;

const expr = (e: any): any => {
  switch (e.kind) {
    case K.ParenthesizedExpression: case K.AsExpression: case K.NonNullExpression: return expr(e.expression);
    case K.Identifier: return ["id", e.text];
    case K.BigIntLiteral: return ["big", String(BigInt(e.text.slice(0, -1)))];
    case K.NumericLiteral: return ["num", e.text];
    case K.StringLiteral: return ["str", e.text];
    case K.TrueKeyword: return ["bool", true];
    case K.FalseKeyword: return ["bool", false];
    case K.NullKeyword: return ["null"];
    case K.ObjectLiteralExpression: return ["obj", e.properties.map((p: any) =>
      p.kind === K.SpreadAssignment ? [null, expr(p.expression)]
      : p.kind === K.ShorthandPropertyAssignment ? [p.name.text, ["id", p.name.text]]
      : [p.name.text, expr(p.initializer)])];
    case K.ArrayLiteralExpression: return ["arr", e.elements.map(expr)];
    case K.SpreadElement: return ["dots", expr(e.expression)];
    case K.PropertyAccessExpression: return ["mem", expr(e.expression), e.name.text];
    case K.ElementAccessExpression: return ["idx", expr(e.expression), expr(e.argumentExpression)];
    case K.CallExpression: return [e.typeArguments ? "call with types" : "call", expr(e.expression), e.arguments.map(expr)];
    case K.PrefixUnaryExpression: return [e.operator === K.MinusToken ? "neg" : e.operator === K.ExclamationToken ? "not" : K[e.operator], expr(e.operand)];
    case K.BinaryExpression: return ["bin", e.operatorToken.getText(), expr(e.left), expr(e.right)];
    case K.TypeOfExpression: return ["typeof", expr(e.expression)];
    case K.ConditionalExpression: return ["cond", expr(e.condition), expr(e.whenTrue), expr(e.whenFalse)];
  }
  return ["other", K[e.kind]];
};
// (rt.ts has `if (c) return e;`, which is `if (c) { return e; }`)
const block = (b: any): any => b.kind === K.Block ? b.statements.map(stmt) : b.kind === K.ReturnStatement ? [stmt(b)] : ["not a block"];
const stmt = (s: any): any => {
  switch (s.kind) {
    case K.VariableStatement: {
      const [d] = s.declarationList.declarations;
      const word = s.declarationList.flags & ts.NodeFlags.Const ? "const" : "let";
      return d.initializer ? [word, d.name.text, expr(d.initializer)] : [word, d.name.text];
    }
    case K.ExpressionStatement: {
      const e = s.expression;
      if (e.kind === K.BinaryExpression && e.operatorToken.kind === K.EqualsToken) {
        const to = e.left;
        return to.kind === K.ElementAccessExpression ? ["setAt", to.expression.text, expr(to.argumentExpression), expr(e.right)] : ["set", to.text, expr(e.right)];
      }
      if (e.kind === K.CallExpression && e.expression.name?.text === "push" && e.arguments.length === 1) return ["push", e.expression.expression.text, expr(e.arguments[0])];
      return ["other", K[e.kind]];
    }
    case K.ReturnStatement: return ["return", s.expression ? expr(s.expression) : null];
    case K.ContinueStatement: return ["continue"];
    case K.BreakStatement: return ["break"];
    case K.Block: return ["block", block(s)];
    case K.IfStatement: return ["if", expr(s.expression), block(s.thenStatement), s.elseStatement ? block(s.elseStatement) : null];
    case K.WhileStatement: return s.expression.kind === K.TrueKeyword ? ["while", block(s.statement)] : ["while", expr(s.expression), block(s.statement)];
    case K.SwitchStatement: {
      const cases: any[] = []; let names: string[] = []; let otherwise: any = null;
      for (const c of s.caseBlock.clauses) {
        const body = c.statements.length ? block(c.statements[0]) : null;
        if (c.kind === K.DefaultClause) { otherwise = body; continue; }
        names.push(c.expression.text);
        if (body) { cases.push([names, body]); names = []; }
      }
      return ["switch", expr(s.expression), cases, otherwise];
    }
  }
  return ["other", K[s.kind]];
};

let read = 0, wrong = 0; const unread: string[] = [];
for (const l of readFileSync(process.argv[3]!, "utf8").split("\n")) {
  if (l === "") continue;
  const { text, tree, read: ok } = JSON.parse(l);
  if (!ok) { unread.push(text); continue; }
  const file = ts.createSourceFile("f.ts", text, ts.ScriptTarget.ESNext, true);
  const f = file.statements[0];
  const theirs = [f.name.text, f.parameters.map((p: any) => p.name.text), block(f.body)];
  read++;
  if (file.parseDiagnostics.length || file.statements.length !== 1 || JSON.stringify(theirs) !== JSON.stringify(tree)) {
    if (wrong++ < 3) console.error(`TypeScript reads this otherwise (${file.parseDiagnostics.map((d: any) => d.messageText).join("; ")}):\n${text}\nleanto: ${JSON.stringify(tree)}\ntheirs: ${JSON.stringify(theirs)}\n`);
  }
}
const names = unread.map((t) => /function (\w+)/.exec(t)?.[1]);
console.log(`read.test: ${read} functions read as TypeScript reads them, but for ${wrong}; ${unread.length} not read${process.env.SHOW ? `: ${names.join(" ")}\n${unread.slice(0, 3).join("\n")}` : ""}`);
if (wrong || read < Number(process.argv[4] ?? 1)) process.exit(1);
