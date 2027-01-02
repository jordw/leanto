// What TypeScript's parser finds in a whole file, in the form of `fileTree` (tests/printer/TS.lean): the imports, the declarations with
// their types, and the comments before each, in order.
export const fileConverter = (ts: any, block: (b: any) => any) => {
  const K = ts.SyntaxKind;
  const other = (n: any): any => ["other", K[n.kind]];
  const parts = (n: any): string[] => n.kind === K.QualifiedName ? [...parts(n.left), n.right.text] : [n.text];
  const words = (ns: any): string[] => (ns ?? []).map((p: any) => p.name.text);
  const has = (n: any, kind: number) => (n.modifiers ?? []).some((m: any) => m.kind === kind);
  const field = (m: any): any => m.kind === K.PropertySignature && has(m, K.ReadonlyKeyword) && !m.questionToken && m.type ? [m.name.text, type(m.type)] : other(m);
  const type = (t: any): any => {
    switch (t.kind) {
      case K.ParenthesizedType: return type(t.type);
      case K.TypeReference: return ["name", parts(t.typeName), (t.typeArguments ?? []).map(type)];
      case K.LiteralType:
        if (t.literal.kind === K.StringLiteral) return ["lit", t.literal.text];
        return [K.NullKeyword, K.TrueKeyword, K.FalseKeyword].includes(t.literal.kind) ? ["name", [t.literal.getText()], []] : other(t.literal);
      case K.TypeOperator: {
        if (t.operator !== K.ReadonlyKeyword) return other(t);
        if (t.type.kind === K.ArrayType) return ["arr", type(t.type.elementType)];
        return t.type.kind === K.TupleType ? ["tup", t.type.elements.map(type)] : other(t);
      }
      case K.UnionType: return t.types.length === 1 ? type(t.types[0]) : ["union", t.types.map(type)];
      case K.TypeLiteral: return ["tobj", t.members.map(field)];
      case K.FunctionType:
        if (t.typeParameters || t.parameters.some((p: any, i: number) => p.name.text !== `a${i}` || p.questionToken || !p.type)) return other(t);
        return ["fn", t.parameters.map((p: any) => type(p.type)), type(t.type)];
    }
    // (`bigint`, `string`, …)
    return K[t.kind].endsWith("Keyword") ? ["name", [t.getText()], []] : other(t);
  };
  const declaration = (s: any): any => {
    const exported = has(s, K.ExportKeyword);
    switch (s.kind) {
      case K.ImportDeclaration: {
        const names = s.importClause?.namedBindings;
        return names?.kind === K.NamespaceImport && !s.importClause.name ? ["import", names.name.text, s.moduleSpecifier.text] : other(s);
      }
      case K.TypeAliasDeclaration: return exported ? ["alias", s.name.text, words(s.typeParameters), type(s.type)] : other(s);
      case K.InterfaceDeclaration: return exported && !s.heritageClauses ? ["record", s.name.text, words(s.typeParameters), s.members.map(field)] : other(s);
      case K.FunctionDeclaration:
        return ["func", exported, s.name.text, words(s.typeParameters), s.parameters.map((p: any) => p.type ? [p.name.text, type(p.type)] : other(p)),
          s.type ? type(s.type) : null, block(s.body)];
    }
    return other(s);
  };
  // the comments before `pos`: a line's, or a doc's text without what it is framed in
  const comments = (text: string, pos: number): any[] => (ts.getLeadingCommentRanges(text, pos) ?? []).map((r: any) => {
    const c: string = text.slice(r.pos, r.end);
    if (c.startsWith("//")) return ["//", c.slice(3)];
    if (!c.startsWith("/**")) return ["other comment", c];
    const inner = c.slice(3, -2);
    const lines = inner.startsWith("\n") ? inner.split("\n").slice(1, -1).map((l) => l.replace(/^ \*( |$)/, "")) : [inner.slice(1, -1)];
    return ["doc", lines.join("\n").replaceAll("*\u200b/", "*/")];
  });
  return (file: any): any[] => [...file.statements, file.endOfFileToken].flatMap((s: any) =>
    [...comments(file.text, s.pos), ...(s.kind === K.EndOfFileToken ? [] : [declaration(s)])]);
};
