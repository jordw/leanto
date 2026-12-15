// The small SQL-schema reader behind the Billing row adapter's drift check.
// It reads CREATE TABLE statements using the subset a host mapping needs:
// column names, types, NOT NULL, PRIMARY KEY and the STRICT table option.
// It is deliberately not a general SQL parser; the point is to fail when a
// database column the adapter maps is renamed, retyped, made nullable or
// gains an unmapped sibling.

export interface ColumnSpec {
  readonly type: string;
  readonly notNull?: boolean;
  readonly primaryKey?: boolean;
}

export interface TableSpec {
  readonly name: string;
  readonly strict?: boolean;
  readonly columns: Readonly<Record<string, ColumnSpec>>;
}

export interface ParsedColumn {
  readonly name: string;
  readonly type: string;
  readonly notNull: boolean;
  readonly primaryKey: boolean;
}

export interface ParsedTable {
  readonly name: string;
  readonly strict: boolean;
  readonly columns: readonly ParsedColumn[];
}

function stripComments(sql: string): string {
  return sql.replace(/\/\*[\s\S]*?\*\//g, " ").replace(/--[^\n\r]*/g, " ");
}

/** Index of the closing parenthesis for `open`, or -1. Handles quotes. */
function matchingClose(s: string, open: number): number {
  let depth = 0;
  let quote: string | null = null;
  for (let i = open; i < s.length; i++) {
    const c = s[i];
    if (quote !== null) {
      if (c === quote) {
        if (quote === "'" && s[i + 1] === "'") i++;
        else quote = null;
      }
      continue;
    }
    if (c === "'" || c === '"' || c === "`") {
      quote = c;
    } else if (c === "[") {
      quote = "]";
    } else if (c === "(") {
      depth++;
    } else if (c === ")") {
      depth--;
      if (depth === 0) return i;
    }
  }
  return -1;
}

/** Split a column list on top-level commas, leaving parentheses and quotes. */
function splitColumns(body: string): string[] {
  const parts: string[] = [];
  let start = 0;
  let depth = 0;
  let quote: string | null = null;
  for (let i = 0; i < body.length; i++) {
    const c = body[i];
    if (quote !== null) {
      if (c === quote) {
        if (quote === "'" && body[i + 1] === "'") i++;
        else quote = null;
      }
      continue;
    }
    if (c === "'" || c === '"' || c === "`") quote = c;
    else if (c === "[") quote = "]";
    else if (c === "(") depth++;
    else if (c === ")") depth--;
    else if (c === "," && depth === 0) {
      parts.push(body.slice(start, i));
      start = i + 1;
    }
  }
  parts.push(body.slice(start));
  return parts;
}

function unquoteIdentifier(s: string): string {
  if (s.length >= 2) {
    const first = s[0];
    const last = s[s.length - 1];
    if ((first === '"' && last === '"') || (first === "`" && last === "`") || (first === "[" && last === "]")) {
      return s.slice(1, -1);
    }
  }
  return s;
}

export function normalizeSqlType(type: string): string {
  const upper = type.trim().toUpperCase();
  if (upper === "INT") return "INTEGER";
  if (upper === "BOOL" || upper === "BOOLEAN") return "BOOLEAN";
  const paren = upper.indexOf("(");
  return (paren >= 0 ? upper.slice(0, paren) : upper).trim();
}

/** Parse the `CREATE TABLE <name> (...)` statement for `table`. */
export function parseCreateTable(sql: string, table: string): ParsedTable {
  const clean = stripComments(sql);
  const re = /CREATE\s+TABLE\s+(?:IF\s+NOT\s+EXISTS\s+)?("[^"]+"|`[^`]+`|\[[^\]]+\]|[A-Za-z_][A-Za-z0-9_]*)\s*\(/gi;
  let match: RegExpExecArray | null;
  while ((match = re.exec(clean)) !== null) {
    const name = unquoteIdentifier(match[1] ?? "");
    if (name.toLowerCase() !== table.toLowerCase()) continue;
    const open = match.index + match[0].length - 1;
    const close = matchingClose(clean, open);
    if (close < 0) throw new Error(`${table}: unterminated CREATE TABLE`);
    const tailEnd = clean.indexOf(";", close);
    const tail = clean.slice(close + 1, tailEnd < 0 ? clean.length : tailEnd);
    const columns: ParsedColumn[] = [];
    const seen = new Set<string>();
    for (const raw of splitColumns(clean.slice(open + 1, close))) {
      const part = raw.trim();
      if (!part) continue;
      if (/^(CONSTRAINT|PRIMARY\s+KEY|UNIQUE|CHECK|FOREIGN\s+KEY)\b/i.test(part)) continue;
      let column: string;
      let rest: string;
      const quoted = /^("(?:[^"]|"")+"|`[^`]+`|\[[^\]]+\])\s*([\s\S]*)$/.exec(part);
      if (quoted) {
        column = unquoteIdentifier(quoted[1] ?? "");
        rest = (quoted[2] ?? "").trim();
      } else {
        const plain = /^([A-Za-z_][A-Za-z0-9_]*)\s+([\s\S]*)$/.exec(part);
        if (!plain) throw new Error(`${table}: cannot parse column '${part}'`);
        column = plain[1] ?? "";
        rest = (plain[2] ?? "").trim();
      }
      const typeMatch = /^([A-Za-z_][A-Za-z0-9_]*)(?:\s*\([^)]*\))?/.exec(rest);
      if (!typeMatch) throw new Error(`${table}.${column}: no column type`);
      if (seen.has(column)) throw new Error(`${table}: duplicate column ${column}`);
      seen.add(column);
      const upper = rest.toUpperCase();
      const primaryKey = /\bPRIMARY\s+KEY\b/.test(upper);
      const notNull = primaryKey || /\bNOT\s+NULL\b/.test(upper);
      columns.push({ name: column, type: normalizeSqlType(typeMatch[1] ?? ""), notNull, primaryKey });
    }
    if (columns.length === 0) throw new Error(`${table}: no columns`);
    return { name, strict: /\bSTRICT\b/i.test(tail), columns };
  }
  throw new Error(`${table}: no CREATE TABLE statement in schema`);
}

/** Errors when `expected` does not match the schema's `CREATE TABLE`. */
export function checkTable(sql: string, expected: TableSpec): string[] {
  let parsed: ParsedTable;
  try {
    parsed = parseCreateTable(sql, expected.name);
  } catch (e) {
    return [e instanceof Error ? e.message : String(e)];
  }
  const errors: string[] = [];
  if (expected.strict === true && !parsed.strict) {
    errors.push(`${expected.name}: table must be STRICT`);
  }
  const actual = new Map(parsed.columns.map((c) => [c.name, c]));
  const mapped = new Set<string>();
  for (const [name, spec] of Object.entries(expected.columns)) {
    const col = actual.get(name);
    if (col === undefined) {
      errors.push(`${expected.name}.${name}: missing column (expected ${normalizeSqlType(spec.type)})`);
      continue;
    }
    mapped.add(name);
    if (col.type !== normalizeSqlType(spec.type)) {
      errors.push(`${expected.name}.${name}: type is ${col.type}, expected ${normalizeSqlType(spec.type)}`);
    }
    if (spec.notNull !== undefined && col.notNull !== spec.notNull) {
      errors.push(`${expected.name}.${name}: ${spec.notNull ? "must be NOT NULL" : "must allow NULL"}`);
    }
    if (spec.primaryKey !== undefined && col.primaryKey !== spec.primaryKey) {
      errors.push(`${expected.name}.${name}: ${spec.primaryKey ? "must be PRIMARY KEY" : "must not be PRIMARY KEY"}`);
    }
  }
  for (const col of parsed.columns) {
    if (!mapped.has(col.name) && expected.columns[col.name] === undefined) {
      errors.push(`${expected.name}.${col.name}: column is not mapped by the adapter`);
    }
  }
  return errors;
}
