// What a Go printer writes, against Go's own parser (go/parser, go/ast), and run.
//
//	go run check.go < <lines>        each tree is what Go finds in its text
//	go run check.go -show < <lines>  what Go finds in each text
//
// A line is {"id", "text", "tree"}: text is a function's body, and tree the list of its statements; or text is an expression, and tree that
// expression; or, with "kind": "file", text is a whole file. A last line {"end": n} says how many lines there were before it. Lines with
// "fault" hold what a printer with that fault writes: a line before them names all faults, and each has to have a text that is not read as its
// tree. With "value" (and "args", strings as their characters'
// numbers), the text is also compiled and run, and has to give that value: {"str": [characters]}, {"num": digits}, {"big": digits} of a
// *big.Int, or {"bool": b}. An expression that is run may use the parameter x, as a body may: a string if "args" has one, else nothing.
//
// The JSON of a tree is that of the TypeScript printer's test (tests/fixtures/small/JsonTS.lean), with what Go has besides. Parentheses are
// not in it. `typ` is a type's text as go/types writes it (`[]*rt.List[T]`).
//
//	["id", x]  ["bool", b]  ["null"] (nil)  ["num", digits]  ["chr", digits]  ["str", s]
//	["neg", e]  ["not", e]  ["*", e]  ["&", e]  ["^", e]  ["+", e]  ["<-", e]  ["bin", op, a, b]
//	["mem", e, f]  ["idx", e, i]  ["idxs", e, [i, ...]]  ["slice", e, i | null, j | null]
//	["call", f, [a, ...]]  (the last may be ["dots", a])
//	["obj", typ | null, [[key | null, value], ...]]  (a key that is a name is that string, another is an expression)
//	["cast", typ | "type", e]  (`e.(T)`)  ["type", typ]  (a type where a value could be: `[]T(x)`)  ["func", typ, body]
//
//	["var", x, typ | null, e | null]  ["define", [x, ...], [e, ...]]  ["set", x, e]  ["setAt", x, i, e]  ["setF", x, f, e]
//	["assign", op, [to, ...], [e, ...]]  (any other assignment)  ["expr", e]  ["return", e, ...]  ["continue"]  ["break"]  ["block", body]
//	["while", body]  ["while", q, body]  ["if", q, then, else | null]  ["ifInit", statement, q, then, else | null]
//	["for", statement | null, q | null, statement | null, body]  ["range", key, value | null, e, body]  ["inc", "++" | "--", e]
//	["vars", [x, ...], typ | null, [e, ...]]  (a `var` of several names)  ["slice3", e, i | null, j | null, k | null]
//	["switch", e | null, [[[label, ...], body], ...], default | null]
//	["typeswitch", name | null, e, [[[typ, ...], body], ...], default | null]
//
// A file is ["file", package, [[name, path], ...], [declaration, ...]]. A declaration is
//
//	["struct", doc, name, [type parameter, ...], [[doc, name, typ], ...]]  ["type", doc, name, typ]  ["consts", doc, [[name, typ, e], ...]]
//	["iface", doc, name, [type parameter, ...], [[method, [typ, ...]], ...]]  ["const", doc, name, e]  ["var", doc, name, typ]
//	["func", doc, receiver | null, name, [type parameter, ...], [[name | null, typ], ...], [typ, ...], body]
//
// where a doc is the words of a comment's lines, without the marks of a list.
//
// Anything else is ["other", what], which no tree is. (A default that isn't the last case is one.)
package main

import (
	"bufio"
	"encoding/json"
	"flag"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"unicode/utf8"
)

type tree = []any

func list[T any](xs []T, f func(T) any) tree {
	out := tree{}
	for _, x := range xs {
		out = append(out, f(x))
	}
	return out
}

func other(x any) tree { return tree{"other", fmt.Sprintf("%T", x)} }

// a string of a literal, if JSON can hold it as it is
func str(kind string, s string) tree {
	if !utf8.ValidString(s) {
		return tree{"other", "a string that is no UTF-8"}
	}
	return tree{kind, s}
}

func maybe(e ast.Expr) any {
	if e == nil {
		return nil
	}
	return expr(e)
}

func expr(e ast.Expr) any {
	switch e := e.(type) {
	case *ast.ParenExpr:
		return expr(e.X)
	case *ast.Ident:
		switch e.Name {
		case "true", "false":
			return tree{"bool", e.Name == "true"}
		case "nil":
			return tree{"null"}
		}
		return tree{"id", e.Name}
	case *ast.BasicLit:
		switch e.Kind {
		case token.INT:
			if n, ok := new(big.Int).SetString(e.Value, 0); ok {
				return tree{"num", n.String()}
			}
		case token.CHAR:
			if c, _, _, err := strconv.UnquoteChar(e.Value[1:len(e.Value)-1], '\''); err == nil {
				return tree{"chr", strconv.Itoa(int(c))}
			}
		case token.STRING:
			if s, err := strconv.Unquote(e.Value); err == nil {
				return str("str", s)
			}
		}
		return other(e)
	case *ast.UnaryExpr:
		switch e.Op {
		case token.SUB:
			return tree{"neg", expr(e.X)}
		case token.NOT:
			return tree{"not", expr(e.X)}
		}
		return tree{e.Op.String(), expr(e.X)}
	case *ast.StarExpr:
		return tree{"*", expr(e.X)}
	case *ast.BinaryExpr:
		return tree{"bin", e.Op.String(), expr(e.X), expr(e.Y)}
	case *ast.SelectorExpr:
		return tree{"mem", expr(e.X), e.Sel.Name}
	case *ast.IndexExpr:
		return tree{"idx", expr(e.X), expr(e.Index)}
	case *ast.IndexListExpr:
		return tree{"idxs", expr(e.X), list(e.Indices, expr)}
	case *ast.SliceExpr:
		if e.Slice3 {
			return tree{"slice3", expr(e.X), maybe(e.Low), maybe(e.High), maybe(e.Max)}
		}
		return tree{"slice", expr(e.X), maybe(e.Low), maybe(e.High)}
	case *ast.CallExpr:
		args := list(e.Args, expr)
		if e.Ellipsis.IsValid() && len(args) > 0 {
			args[len(args)-1] = tree{"dots", args[len(args)-1]}
		}
		return tree{"call", expr(e.Fun), args}
	case *ast.CompositeLit:
		var t any
		if e.Type != nil {
			t = types.ExprString(e.Type)
		}
		return tree{"obj", t, list(e.Elts, func(e ast.Expr) any {
			kv, ok := e.(*ast.KeyValueExpr)
			if !ok {
				return tree{nil, expr(e)}
			}
			if k, ok := kv.Key.(*ast.Ident); ok {
				return tree{k.Name, expr(kv.Value)}
			}
			return tree{expr(kv.Key), expr(kv.Value)}
		})}
	case *ast.TypeAssertExpr:
		if e.Type == nil {
			return tree{"cast", "type", expr(e.X)}
		}
		return tree{"cast", types.ExprString(e.Type), expr(e.X)}
	case *ast.ArrayType, *ast.MapType, *ast.FuncType, *ast.ChanType, *ast.StructType, *ast.InterfaceType:
		return tree{"type", types.ExprString(e)}
	case *ast.FuncLit:
		return tree{"func", types.ExprString(e.Type), block(e.Body.List)}
	}
	return other(e)
}

func block(b []ast.Stmt) tree { return list(b, stmt) }

func names(es []ast.Expr) (out []string, ok bool) {
	for _, e := range es {
		x, is := e.(*ast.Ident)
		if !is {
			return nil, false
		}
		out = append(out, x.Name)
	}
	return out, true
}

// the cases of a switch: its labels and statements, and the default, which has to be the last
func cases(b *ast.BlockStmt, label func(ast.Expr) any) (tree, any, bool) {
	cs, last := tree{}, any(nil)
	for i, s := range b.List {
		c := s.(*ast.CaseClause)
		if c.List != nil {
			cs = append(cs, tree{list(c.List, label), block(c.Body)})
		} else if i != len(b.List)-1 {
			return nil, nil, false
		} else {
			last = block(c.Body)
		}
	}
	return cs, last, true
}

func stmt(s ast.Stmt) any {
	switch s := s.(type) {
	case *ast.DeclStmt:
		d, ok := s.Decl.(*ast.GenDecl)
		if !ok || d.Tok != token.VAR || len(d.Specs) != 1 {
			break
		}
		v := d.Specs[0].(*ast.ValueSpec)
		if len(v.Names) > 1 {
			return tree{"vars", list(v.Names, func(x *ast.Ident) any { return x.Name }), typ(v.Type), list(v.Values, expr)}
		}
		if len(v.Values) > 1 {
			break
		}
		var t, e any
		if v.Type != nil {
			t = types.ExprString(v.Type)
		}
		if len(v.Values) == 1 {
			e = expr(v.Values[0])
		}
		return tree{"var", v.Names[0].Name, t, e}
	case *ast.AssignStmt:
		if s.Tok == token.DEFINE {
			if xs, ok := names(s.Lhs); ok {
				return tree{"define", xs, list(s.Rhs, expr)}
			}
		}
		if s.Tok == token.ASSIGN && len(s.Lhs) == 1 && len(s.Rhs) == 1 {
			e := expr(s.Rhs[0])
			switch to := s.Lhs[0].(type) {
			case *ast.Ident:
				return tree{"set", to.Name, e}
			case *ast.IndexExpr:
				if x, ok := to.X.(*ast.Ident); ok {
					return tree{"setAt", x.Name, expr(to.Index), e}
				}
			case *ast.SelectorExpr:
				if x, ok := to.X.(*ast.Ident); ok {
					return tree{"setF", x.Name, to.Sel.Name, e}
				}
			}
		}
		return tree{"assign", s.Tok.String(), list(s.Lhs, expr), list(s.Rhs, expr)}
	case *ast.ExprStmt:
		return tree{"expr", expr(s.X)}
	case *ast.ReturnStmt:
		return append(tree{"return"}, list(s.Results, expr)...)
	case *ast.BranchStmt:
		if s.Label == nil && (s.Tok == token.CONTINUE || s.Tok == token.BREAK) {
			return tree{s.Tok.String()}
		}
	case *ast.BlockStmt:
		return tree{"block", block(s.List)}
	case *ast.ForStmt:
		if s.Init == nil && s.Post == nil {
			if s.Cond == nil {
				return tree{"while", block(s.Body.List)}
			}
			return tree{"while", expr(s.Cond), block(s.Body.List)}
		}
		var init, post any
		if s.Init != nil {
			init = stmt(s.Init)
		}
		if s.Post != nil {
			post = stmt(s.Post)
		}
		return tree{"for", init, maybe(s.Cond), post, block(s.Body.List)}
	case *ast.RangeStmt:
		if s.Tok == token.DEFINE {
			return tree{"range", maybe(s.Key), maybe(s.Value), expr(s.X), block(s.Body.List)}
		}
	case *ast.IncDecStmt:
		return tree{"inc", s.Tok.String(), expr(s.X)}
	case *ast.IfStmt:
		var no any
		switch b := s.Else.(type) {
		case *ast.BlockStmt:
			no = block(b.List)
		case *ast.IfStmt:
			no = tree{stmt(b)}
		}
		if s.Init != nil {
			return tree{"ifInit", stmt(s.Init), expr(s.Cond), block(s.Body.List), no}
		}
		return tree{"if", expr(s.Cond), block(s.Body.List), no}
	case *ast.SwitchStmt:
		if cs, d, ok := cases(s.Body, expr); ok && s.Init == nil {
			return tree{"switch", maybe(s.Tag), cs, d}
		}
	case *ast.TypeSwitchStmt:
		var name any
		var of ast.Expr
		switch a := s.Assign.(type) {
		case *ast.ExprStmt:
			of = a.X
		case *ast.AssignStmt:
			name, of = a.Lhs[0].(*ast.Ident).Name, a.Rhs[0]
		}
		cs, d, ok := cases(s.Body, func(e ast.Expr) any { return types.ExprString(e) })
		if ok && s.Init == nil {
			return tree{"typeswitch", name, expr(of.(*ast.TypeAssertExpr).X), cs, d}
		}
	}
	return other(s)
}

// the words of a comment, without `//` and the mark of a list
func doc(g *ast.CommentGroup) tree {
	out := tree{}
	if g == nil {
		return out
	}
	for _, c := range g.List {
		l := strings.TrimLeft(strings.TrimPrefix(c.Text, "//"), " \t")
		if len(l) >= 2 && strings.ContainsRune("*-+", rune(l[0])) && l[1] == ' ' {
			l = strings.TrimLeft(l[2:], " ")
		}
		if l != "" {
			out = append(out, l)
		}
	}
	return out
}

func typ(e ast.Expr) any {
	if e == nil {
		return nil
	}
	return types.ExprString(e)
}

// the fields of a list, one for each name (and one for a type with no name)
func fields(l *ast.FieldList, f func(name any, t ast.Expr, doc *ast.CommentGroup) any) tree {
	out := tree{}
	if l == nil {
		return out
	}
	for _, x := range l.List {
		if len(x.Names) == 0 {
			out = append(out, f(nil, x.Type, x.Doc))
		}
		for _, n := range x.Names {
			out = append(out, f(n.Name, x.Type, x.Doc))
		}
	}
	return out
}

func param(name any, t ast.Expr, _ *ast.CommentGroup) any { return tree{name, typ(t)} }

func typeOnly(_ any, t ast.Expr, _ *ast.CommentGroup) any { return typ(t) }

func typeParams(l *ast.FieldList) tree {
	return fields(l, func(name any, t ast.Expr, _ *ast.CommentGroup) any {
		if types.ExprString(t) != "any" {
			return other(t)
		}
		return name
	})
}

func decl(d ast.Decl) any {
	switch d := d.(type) {
	case *ast.FuncDecl:
		if d.Body == nil {
			break
		}
		var recv any
		if d.Recv != nil {
			r := fields(d.Recv, param)
			if len(r) != 1 {
				break
			}
			recv = r[0]
		}
		return tree{"func", doc(d.Doc), recv, d.Name.Name, typeParams(d.Type.TypeParams), fields(d.Type.Params, param),
			fields(d.Type.Results, typeOnly), block(d.Body.List)}
	case *ast.GenDecl:
		if d.Tok == token.CONST && d.Lparen.IsValid() {
			return tree{"consts", doc(d.Doc), list(d.Specs, func(s ast.Spec) any {
				v := s.(*ast.ValueSpec)
				if len(v.Names) != 1 || len(v.Values) > 1 {
					return other(s)
				}
				var e any
				if len(v.Values) == 1 {
					e = expr(v.Values[0])
				}
				return tree{v.Names[0].Name, typ(v.Type), e}
			})}
		}
		if len(d.Specs) != 1 {
			break
		}
		switch s := d.Specs[0].(type) {
		case *ast.TypeSpec:
			if s.Assign.IsValid() {
				break
			}
			switch t := s.Type.(type) {
			case *ast.StructType:
				return tree{"struct", doc(d.Doc), s.Name.Name, typeParams(s.TypeParams), fields(t.Fields, func(name any, t ast.Expr, d *ast.CommentGroup) any {
					return tree{doc(d), name, typ(t)}
				})}
			case *ast.InterfaceType:
				return tree{"iface", doc(d.Doc), s.Name.Name, typeParams(s.TypeParams), fields(t.Methods, func(name any, t ast.Expr, _ *ast.CommentGroup) any {
					f, ok := t.(*ast.FuncType)
					if !ok || f.Results != nil {
						return other(t)
					}
					return tree{name, fields(f.Params, typeOnly)}
				})}
			default:
				if s.TypeParams == nil {
					return tree{"type", doc(d.Doc), s.Name.Name, typ(t)}
				}
			}
		case *ast.ValueSpec:
			if len(s.Names) != 1 {
				break
			}
			if d.Tok == token.CONST && len(s.Values) == 1 && s.Type == nil {
				return tree{"const", doc(d.Doc), s.Names[0].Name, expr(s.Values[0])}
			}
			if d.Tok == token.VAR && len(s.Values) == 0 {
				return tree{"var", doc(d.Doc), s.Names[0].Name, typ(s.Type)}
			}
		}
	}
	return other(d)
}

// what Go finds in a whole file
func parsedFile(text string) (any, error) {
	f, err := parser.ParseFile(token.NewFileSet(), "f.go", text, parser.ParseComments|parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	imports, decls := tree{}, tree{}
	for _, d := range f.Decls {
		if g, ok := d.(*ast.GenDecl); ok && g.Tok == token.IMPORT {
			for _, s := range g.Specs {
				i := s.(*ast.ImportSpec)
				name := ""
				if i.Name != nil {
					name = i.Name.Name
				}
				path, _ := strconv.Unquote(i.Path.Value)
				imports = append(imports, tree{name, path})
			}
		} else {
			decls = append(decls, decl(d))
		}
	}
	return tree{"file", f.Name.Name, imports, decls}, nil
}

// what Go finds in a text: a function's body, or an expression
func parsed(text string, isExpr bool) (any, error) {
	before := "package p\nfunc f() {\n"
	if isExpr {
		before += "return "
	}
	f, err := parser.ParseFile(token.NewFileSet(), "f.go", before+text+"\n}\n", parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	d, ok := f.Decls[0].(*ast.FuncDecl)
	if len(f.Decls) != 1 || !ok {
		return nil, fmt.Errorf("not one function")
	}
	if !isExpr {
		return block(d.Body.List), nil
	}
	if r, ok := d.Body.List[0].(*ast.ReturnStmt); ok && len(d.Body.List) == 1 && len(r.Results) == 1 {
		return expr(r.Results[0]), nil
	}
	return nil, fmt.Errorf("not one expression")
}

type line struct {
	Kind   string
	Fault  string
	Faults []string
	// faults that no text shows, and why that is no harm
	Harmless map[string]string
	ID       string
	Text     string
	Tree     json.RawMessage
	Value    json.RawMessage
	Args     [][]rune
	End      *int
}

// (an expression's tree begins with its name, a body's is a list of statements)
func (l line) isExpr() bool {
	var t []any
	if json.Unmarshal(l.Tree, &t) != nil || len(t) == 0 {
		return false
	}
	_, ok := t[0].(string)
	return ok
}

// JSON with one spelling, so that two can be compared
func canon(j []byte) string {
	var v any
	d := json.NewDecoder(strings.NewReader(string(j)))
	d.UseNumber()
	if err := d.Decode(&v); err != nil {
		return "not JSON: " + err.Error()
	}
	out, _ := json.Marshal(v)
	return string(out)
}

const prelude = `package main

import (
	"fmt"
	"math/big"
	"reflect"
	"unicode/utf8"
)

func codes(s string) string {
	if !utf8.ValidString(s) {
		return "\"no UTF-8\""
	}
	out := "["
	for i, c := range []rune(s) {
		if i > 0 {
			out += ","
		}
		out += fmt.Sprint(c)
	}
	return out + "]"
}

func show(n int, f func() any) {
	defer func() {
		if p := recover(); p != nil {
			fmt.Printf("%d {\"panic\":%q}\n", n, fmt.Sprint(p))
		}
	}()
	v := f()
	if b, ok := v.(*big.Int); ok {
		fmt.Printf("%d {\"big\":\"%s\"}\n", n, b)
		return
	}
	r := reflect.ValueOf(v)
	switch {
	case r.Kind() == reflect.String:
		fmt.Printf("%d {\"str\":%s}\n", n, codes(r.String()))
	case r.Kind() == reflect.Bool:
		fmt.Printf("%d {\"bool\":%v}\n", n, r.Bool())
	case r.CanInt():
		fmt.Printf("%d {\"num\":\"%d\"}\n", n, r.Int())
	case r.CanUint():
		fmt.Printf("%d {\"num\":\"%d\"}\n", n, r.Uint())
	default:
		fmt.Printf("%d {\"other\":%q}\n", n, fmt.Sprintf("%T", v))
	}
}

var _ = big.NewInt
`

// the program that gives the values of the lines, with the line of it where each function begins
func program(ls []line, without map[int]string) (string, map[int]int) {
	var funcs, main strings.Builder
	starts := map[int]int{}
	at := strings.Count(prelude, "\n") + 1
	for n, l := range ls {
		if _, bad := without[n]; bad {
			continue
		}
		body := l.Text
		if l.isExpr() {
			body = "return " + body
		}
		param, arg := "", ""
		if len(l.Args) > 0 {
			param, arg = "x string", strconv.QuoteToASCII(string(l.Args[0]))
		}
		f := fmt.Sprintf("func r%d(%s) any {\n%s\n}\n", n, param, body)
		starts[n] = at
		at += strings.Count(f, "\n")
		funcs.WriteString(f)
		fmt.Fprintf(&main, "\tshow(%d, func() any { return r%d(%s) })\n", n, n, arg)
	}
	return prelude + funcs.String() + "func main() {\n" + main.String() + "}\n", starts
}

// the values of the lines, or why one has none
func run(ls []line) (map[int]string, map[int]string, error) {
	dir, err := os.MkdirTemp("", "printer-go")
	if err != nil {
		return nil, nil, err
	}
	defer os.RemoveAll(dir)
	src, bin := filepath.Join(dir, "main.go"), filepath.Join(dir, "main")
	bad := map[int]string{}
	at := regexp.MustCompile(`main\.go:(\d+):\d+: (.*)`)
	for {
		p, starts := program(ls, bad)
		if err := os.WriteFile(src, []byte(p), 0o600); err != nil {
			return nil, nil, err
		}
		out, err := exec.Command("go", "build", "-gcflags=-e", "-o", bin, src).CombinedOutput()
		if err == nil {
			break
		}
		// leave out the functions that don't compile, and try the others
		found := false
		for _, m := range at.FindAllStringSubmatch(string(out), -1) {
			row, _ := strconv.Atoi(m[1])
			in, from := -1, 0
			for n, s := range starts {
				if s <= row && s > from {
					in, from = n, s
				}
			}
			if _, had := bad[in]; in >= 0 && !had {
				bad[in], found = "does not compile: "+m[2], true
			}
		}
		if !found {
			return nil, nil, fmt.Errorf("go build: %s", out)
		}
	}
	out, err := exec.Command(bin).Output()
	if err != nil {
		return nil, nil, err
	}
	values := map[int]string{}
	for _, l := range strings.Split(strings.TrimSuffix(string(out), "\n"), "\n") {
		if n, v, ok := strings.Cut(l, " "); ok {
			i, _ := strconv.Atoi(n)
			values[i] = canon([]byte(v))
		}
	}
	return values, bad, nil
}

func main() {
	show := flag.Bool("show", false, "print what Go finds in each text")
	flag.Parse()
	in := bufio.NewReader(os.Stdin)
	count, failed, end := 0, 0, -1
	fail := func(format string, a ...any) {
		if failed++; failed <= 12 {
			s := fmt.Sprintf(format, a...)
			fmt.Fprintln(os.Stderr, s[:min(len(s), 1500)])
		}
	}
	var runs []line
	var faults []string
	var harmless map[string]string
	found, faulty := map[string]bool{}, 0
	for {
		b, err := in.ReadBytes('\n')
		if len(b) == 0 && err == io.EOF {
			break
		}
		var l line
		if e := json.Unmarshal(b, &l); e != nil {
			fail("line %d is no JSON: %v", count+1, e)
			break
		}
		if l.End != nil {
			end = *l.End
			continue
		}
		if l.Faults != nil {
			faults, harmless = l.Faults, l.Harmless
			continue
		}
		count++
		if *show {
			// (as the expression that it may be, else as a body)
			t, err := parsed(l.Text, true)
			kind := "expression"
			if err != nil {
				t, err = parsed(l.Text, false)
				kind = "body"
			}
			j, _ := json.Marshal(t)
			if err != nil {
				fmt.Printf("%q\n  no Go: %v\n", l.Text, err)
			} else {
				fmt.Printf("%q\n  %s: %s\n", l.Text, kind, j)
			}
			continue
		}
		read := parsedFile
		if l.Kind != "file" {
			read = func(s string) (any, error) { return parsed(s, l.isExpr()) }
		}
		t, e := read(l.Text)
		if l.Fault != "" {
			faulty++
			if j, _ := json.Marshal(t); e != nil || canon(j) != canon(l.Tree) {
				found[l.Fault] = true
			}
			continue
		}
		if e != nil {
			fail("%s: %v\n%s", l.ID, e, l.Text)
			continue
		}
		if j, _ := json.Marshal(t); canon(j) != canon(l.Tree) {
			fail("%s: another tree\n%s\nthe tree %s\nGo reads %s", l.ID, l.Text, l.Tree, j)
		} else if l.Value != nil {
			runs = append(runs, l)
		}
	}
	if *show {
		return
	}
	if len(runs) > 0 {
		values, bad, err := run(runs)
		if err != nil {
			fail("%v", err)
		} else {
			for n, l := range runs {
				if why, ok := bad[n]; ok {
					fail("%s: %s\n%s", l.ID, why, l.Text)
				} else if values[n] != canon(l.Value) {
					fail("%s: running it gives %s, not %s\n%s", l.ID, values[n], l.Value, l.Text)
				}
			}
		}
	}
	if end != count {
		fail("the trees broke off: %d lines, and the last says %d", count, end)
	}
	if count == 0 {
		fail("no trees")
	}
	if faults != nil {
		missed, known := []string{}, []string{}
		for _, f := range faults {
			_, ok := harmless[f]
			switch {
			case found[f] && ok:
				fail("the fault %q is listed as harmless, and was found", f)
			case !found[f] && ok:
				known = append(known, f)
			case !found[f]:
				missed = append(missed, f)
			}
		}
		if len(missed) > 0 {
			fail("faults that were not found: %s", strings.Join(missed, "; "))
		}
		fmt.Printf("printer go faults: %d of %d faults found; not found, and harmless: %s; %d faulty texts; %d failures\n",
			len(faults)-len(missed)-len(known), len(faults), strings.Join(known, ", "), faulty, failed)
	} else {
		fmt.Printf("printer go: %d trees, %d run; %d failures\n", count, len(runs), failed)
	}
	if failed > 0 {
		os.Exit(1)
	}
}
