# The public items of one generated Rust file (tests/abi.sh), from its text:
#   - a top-level `pub` item (fn, const, static, type, mod, use) as one line,
#     its body left out;
#   - a top-level `pub struct` or `pub enum` with every line of its body
#     (fields and variants, with their attributes), since those are the API;
#   - an `impl` block's header, then its `pub fn` headers (bodies left out)
#     and its closing brace;
#   - the attribute lines (`#[...]`) before items, derives included.
# Generated Rust is one signature per line (rustfmt is skipped), so a
# signature that runs past its line is an error, not a silent cut.
#   awk -f tests/abi-print/rs.awk <file.rs>
# Strings and char literals are blanked before braces are counted.
function strip(s) {
  gsub(/"([^"\\]|\\.)*"/, "\"\"", s)
  gsub(/'([^'\\]|\\.)'/, "''", s)
  sub(/\/\/.*$/, "", s)
  return s
}
function opens(s,   n, t) { t = s; n = gsub(/\{/, "{", t); return n }
function closes(s,  n, t) { t = s; n = gsub(/\}/, "}", t); return n }
function fail(msg) { print FILENAME ":" FNR ": " msg > "/dev/stderr"; failed = 1; exit 1 }
BEGIN { depth = 0; kind = "" }
{
  line = $0
  sub(/[ \t]+$/, "", line)
  s = strip($0)
  if (s ~ /^[ \t]*$/) next
  if (depth == 0) {
    if (line ~ /^#\[/) { print line; next }
    if (line ~ /^pub (struct|enum) /) {
      if (s !~ /\{/) fail("a pub type header that does not open its body on the line")
      kind = "body"; print line
    } else if (line ~ /^impl/) {
      if (s !~ /\{/) fail("an impl that does not open its block on the line: " line)
      kind = "impl"; sub(/ *\{ *$/, "", line); print line
    } else if (line ~ /^pub /) {
      if (s !~ /[{;]/) fail("a pub item that does not end on its line: " line)
      sub(/ *\{ *$/, "", line); print line; kind = ""
    } else if (s ~ /\{/) {
      kind = "other"
    }
  } else if (kind == "body") {
    # every line of the body, at any depth (a variant with fields opens its own
    # block), and the closing brace of the type
    print line
  } else if (depth == 1 && kind == "impl") {
    if (line ~ /^    pub /) {
      if (s !~ /[{;]/) fail("a pub fn that does not end on its line: " line)
      sub(/ *\{ *$/, "", line); print line
    } else if (line ~ /^\}/) print line
  }
  depth += opens(s) - closes(s)
  if (depth < 0) fail("unbalanced braces")
  if (depth == 0) kind = ""
}
END { if (!failed && depth != 0) { print FILENAME ": unbalanced braces at the end" > "/dev/stderr"; exit 1 } }
