// Command go-ast checks that every Go function body leanto printed is the
// text of the tree it was printed from (Leanto/Backend/GoAst.lean): it parses
// the generated files with go/parser, writes each function's body in a
// canonical form (every operator parenthesised, the source's parentheses
// dropped, no layout) and compares it with the canonical form leanto logged
// for the tree (Ast.canonFn), all whitespace removed on both sides.
//
// Usage: go-ast <log> <generated dir>
// The log (LEANTO_GO_AST_LOG) has one line per function:
// <Lean name> TAB <verdict> TAB <file> TAB <Go function> TAB <canonical body>.
package main

import (
	"bufio"
	"bytes"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strings"
	"unicode"
)

func main() {
	if len(os.Args) != 3 {
		fmt.Fprintln(os.Stderr, "usage: go-ast <log> <generated dir>")
		os.Exit(2)
	}
	f, err := os.Open(os.Args[1])
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
	defer f.Close()
	fset := token.NewFileSet()
	files := map[string]map[string]*ast.FuncDecl{}
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<28)
	n, bad := 0, 0
	verdicts := map[string]int{}
	for sc.Scan() {
		parts := strings.SplitN(sc.Text(), "\t", 5)
		if len(parts) != 5 {
			fmt.Fprintf(os.Stderr, "a log line with %d fields\n", len(parts))
			os.Exit(2)
		}
		name, verdict, file, fn, want := parts[0], parts[1], parts[2], parts[3], parts[4]
		verdicts[verdict]++
		decls, ok := files[file]
		if !ok {
			pf, err := parser.ParseFile(fset, filepath.Join(os.Args[2], file), nil, 0)
			if err != nil {
				fmt.Fprintf(os.Stderr, "%s: %v\n", file, err)
				os.Exit(1)
			}
			decls = map[string]*ast.FuncDecl{}
			for _, d := range pf.Decls {
				if fd, ok := d.(*ast.FuncDecl); ok && fd.Recv == nil {
					decls[fd.Name.Name] = fd
				}
			}
			files[file] = decls
		}
		fd, ok := decls[fn]
		if !ok {
			fmt.Printf("%s: no function %s in %s\n", name, fn, file)
			bad++
			continue
		}
		got := noWs(stmts(fd.Body.List))
		n++
		if got != noWs(want) {
			bad++
			if bad <= 20 {
				fmt.Printf("%s (%s in %s): the printed body is not the tree's\n  tree:   %s\n  parsed: %s\n", name, fn, file, noWs(want), got)
			}
		}
	}
	if err := sc.Err(); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
	fmt.Printf("go-ast: %d function bodies parsed back, %d differ from their trees (trees: %v)\n", n, bad, verdicts)
	if bad > 0 || n == 0 {
		os.Exit(1)
	}
}

func noWs(s string) string {
	return strings.Map(func(r rune) rune {
		if unicode.IsSpace(r) {
			return -1
		}
		return r
	}, s)
}

// node prints a node (a type) as go/printer does.
func node(n ast.Node) string {
	var b bytes.Buffer
	if err := format.Node(&b, token.NewFileSet(), n); err != nil {
		return "?"
	}
	return b.String()
}

func stmts(ss []ast.Stmt) string {
	var b strings.Builder
	for _, s := range ss {
		b.WriteString(stmt(s))
	}
	return b.String()
}

func list(es []ast.Expr) string {
	out := make([]string, len(es))
	for i, e := range es {
		out[i] = expr(e)
	}
	return strings.Join(out, ",")
}

func stmt(s ast.Stmt) string {
	switch s := s.(type) {
	case *ast.DeclStmt:
		g := s.Decl.(*ast.GenDecl)
		var b strings.Builder
		for _, sp := range g.Specs {
			v := sp.(*ast.ValueSpec)
			names := make([]string, len(v.Names))
			for i, n := range v.Names {
				names[i] = n.Name
			}
			b.WriteString("var" + strings.Join(names, ",") + node(v.Type))
			if len(v.Values) > 0 {
				b.WriteString("=" + list(v.Values))
			}
		}
		return b.String()
	case *ast.AssignStmt:
		return list(s.Lhs) + s.Tok.String() + list(s.Rhs)
	case *ast.ExprStmt:
		return expr(s.X)
	case *ast.ReturnStmt:
		return "return" + list(s.Results)
	case *ast.BranchStmt:
		return s.Tok.String()
	case *ast.ForStmt:
		if s.Init != nil || s.Cond != nil || s.Post != nil {
			return "?for"
		}
		return "for{" + stmts(s.Body.List) + "}"
	case *ast.IfStmt:
		if s.Init != nil {
			return "?if"
		}
		out := "if" + expr(s.Cond) + "{" + stmts(s.Body.List) + "}"
		switch e := s.Else.(type) {
		case nil:
		case *ast.BlockStmt:
			out += "else{" + stmts(e.List) + "}"
		default:
			out += "else" + stmt(e)
		}
		return out
	case *ast.SwitchStmt:
		if s.Init != nil {
			return "?switch"
		}
		return "switch" + expr(s.Tag) + "{" + clauses(s.Body.List) + "}"
	case *ast.TypeSwitchStmt:
		if s.Init != nil {
			return "?switch"
		}
		var head string
		switch a := s.Assign.(type) {
		case *ast.AssignStmt:
			head = list(a.Lhs) + ":=" + expr(a.Rhs[0].(*ast.TypeAssertExpr).X) + ".(type)"
		case *ast.ExprStmt:
			head = expr(a.X.(*ast.TypeAssertExpr).X) + ".(type)"
		}
		return "switch" + head + "{" + clauses(s.Body.List) + "}"
	case *ast.BlockStmt:
		return "{" + stmts(s.List) + "}"
	}
	return fmt.Sprintf("?%T", s)
}

func clauses(cs []ast.Stmt) string {
	var b strings.Builder
	for _, c := range cs {
		cc := c.(*ast.CaseClause)
		if cc.List == nil {
			b.WriteString("default:")
		} else {
			b.WriteString("case" + list(cc.List) + ":")
		}
		b.WriteString(stmts(cc.Body))
	}
	return b.String()
}

func expr(e ast.Expr) string {
	switch e := e.(type) {
	case *ast.Ident:
		return e.Name
	case *ast.BasicLit:
		return e.Value
	case *ast.ParenExpr:
		return expr(e.X)
	case *ast.UnaryExpr:
		return "(" + e.Op.String() + expr(e.X) + ")"
	case *ast.BinaryExpr:
		return "(" + expr(e.X) + e.Op.String() + expr(e.Y) + ")"
	case *ast.CallExpr:
		return expr(e.Fun) + "(" + list(e.Args) + ")"
	case *ast.SelectorExpr:
		return expr(e.X) + "." + e.Sel.Name
	case *ast.IndexExpr:
		return expr(e.X) + "[" + expr(e.Index) + "]"
	case *ast.IndexListExpr:
		return expr(e.X) + "[" + list(e.Indices) + "]"
	case *ast.SliceExpr:
		if e.High != nil || e.Max != nil || e.Low == nil {
			return "?slice"
		}
		return expr(e.X) + "[" + expr(e.Low) + ":]"
	case *ast.CompositeLit:
		ty := ""
		if e.Type != nil {
			ty = expr(e.Type)
		}
		return ty + "{" + list(e.Elts) + "}"
	case *ast.KeyValueExpr:
		return expr(e.Key) + ":" + expr(e.Value)
	case *ast.FuncLit:
		return node(e.Type) + "{" + stmts(e.Body.List) + "}"
	case *ast.ArrayType, *ast.FuncType, *ast.MapType, *ast.StarExpr, *ast.InterfaceType, *ast.StructType:
		return node(e)
	}
	return fmt.Sprintf("?%T", e)
}
