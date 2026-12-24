// leanto's reader of Go (Leanto/Backend/Go/GoRead.lean) against Go's own parser: whatever both read has to be one tree.
//
//	go run ./read <lines of ReadGo.lean> <how many must have been read>
package main

import (
	"bufio"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"math/big"
	"os"
	"reflect"
	"strconv"
	"strings"
)

type tree = []any

func list[T any](xs []T, f func(T) any) tree {
	out := tree{}
	for _, x := range xs {
		out = append(out, f(x))
	}
	return out
}

// A type's name without its arguments, and its text.
func typ(e ast.Expr) (string, string) {
	args := func(x ast.Expr, as []ast.Expr) (string, string) {
		name, _ := typ(x)
		var ts []string
		for _, a := range as {
			_, t := typ(a)
			ts = append(ts, t)
		}
		return name, name + "[" + strings.Join(ts, ",") + "]"
	}
	switch e := e.(type) {
	case *ast.Ident:
		return e.Name, e.Name
	case *ast.SelectorExpr:
		x := e.X.(*ast.Ident).Name + "." + e.Sel.Name
		return x, x
	case *ast.StarExpr:
		x, t := typ(e.X)
		return x, "*" + t
	case *ast.ArrayType:
		if e.Len != nil {
			break
		}
		_, t := typ(e.Elt)
		return "[]", "[]" + t
	case *ast.IndexExpr:
		return args(e.X, []ast.Expr{e.Index})
	case *ast.IndexListExpr:
		return args(e.X, e.Indices)
	case *ast.FuncType:
		var ps []string
		for _, p := range e.Params.List {
			_, t := typ(p.Type)
			ps = append(ps, t)
		}
		_, r := typ(e.Results.List[0].Type)
		return "func", "func(" + strings.Join(ps, ",") + ")" + r
	}
	return "?", fmt.Sprintf("? %T", e)
}

// rt's name, if that is what e is.
func ofRt(e ast.Expr) (string, bool) {
	if s, ok := e.(*ast.SelectorExpr); ok {
		if x, ok := s.X.(*ast.Ident); ok && x.Name == "rt" {
			return "rt." + s.Sel.Name, true
		}
	}
	return "", false
}

func expr(e ast.Expr) any {
	if x, ok := ofRt(e); ok {
		return tree{"id", x}
	}
	switch e := e.(type) {
	case *ast.ParenExpr:
		return expr(e.X)
	case *ast.Ident:
		return tree{"id", e.Name}
	case *ast.BasicLit:
		switch e.Kind {
		case token.INT:
			n, _ := new(big.Int).SetString(e.Value, 0)
			return tree{"int", n.String()}
		case token.CHAR:
			c, _, _, _ := strconv.UnquoteChar(e.Value[1:len(e.Value)-1], '\'')
			return tree{"chr", strconv.Itoa(int(c))}
		case token.STRING:
			s, _ := strconv.Unquote(e.Value)
			return tree{"str", s}
		}
	case *ast.UnaryExpr:
		return tree{"un", e.Op.String(), expr(e.X)}
	case *ast.StarExpr:
		return tree{"un", "*", expr(e.X)}
	case *ast.BinaryExpr:
		return tree{"bin", e.Op.String(), expr(e.X), expr(e.Y)}
	case *ast.SelectorExpr:
		return tree{"mem", expr(e.X), e.Sel.Name}
	case *ast.IndexExpr:
		// (type arguments of one of rt's, which Go checks)
		if x, ok := ofRt(e.X); ok {
			return tree{"id", x}
		}
		return tree{"idx", expr(e.X), expr(e.Index)}
	case *ast.IndexListExpr:
		if x, ok := ofRt(e.X); ok {
			return tree{"id", x}
		}
	case *ast.CallExpr:
		if i, ok := e.Fun.(*ast.IndexExpr); ok {
			if x, ok := ofRt(i.X); ok && x == "rt.Is" && len(e.Args) == 1 {
				t, _ := typ(i.Index)
				return tree{"isA", expr(e.Args[0]), tree{t}, nil}
			}
		}
		args := list(e.Args, expr)
		if e.Ellipsis.IsValid() {
			args[len(args)-1] = tree{"dots", args[len(args)-1]}
		}
		return tree{"call", expr(e.Fun), args}
	case *ast.CompositeLit:
		name, text := typ(e.Type)
		if name == "[]" {
			name = text
		}
		return tree{"obj", name, list(e.Elts, func(e ast.Expr) any {
			if kv, ok := e.(*ast.KeyValueExpr); ok {
				if k, ok := kv.Key.(*ast.Ident); ok {
					return tree{k.Name, expr(kv.Value)}
				}
			}
			return tree{"other"}
		})}
	case *ast.TypeAssertExpr:
		if e.Type == nil {
			return tree{"cast", "type", expr(e.X)}
		}
		t, _ := typ(e.Type)
		return tree{"cast", t, expr(e.X)}
	}
	return tree{"other", fmt.Sprintf("%T", e)}
}

func block(b []ast.Stmt) tree { return list(b, stmt) }

func stmt(s ast.Stmt) any {
	switch s := s.(type) {
	case *ast.DeclStmt:
		v := s.Decl.(*ast.GenDecl).Specs[0].(*ast.ValueSpec)
		_, t := typ(v.Type)
		if len(v.Names) != 1 || len(v.Values) > 1 {
			break
		}
		if len(v.Values) == 1 {
			return tree{"decl", v.Names[0].Name, t, expr(v.Values[0])}
		}
		return tree{"decl", v.Names[0].Name, t, nil}
	case *ast.AssignStmt:
		if len(s.Lhs) != 1 || len(s.Rhs) != 1 {
			break
		}
		e := expr(s.Rhs[0])
		if m, ok := s.Lhs[0].(*ast.SelectorExpr); ok && s.Tok == token.ASSIGN {
			if x, ok := m.X.(*ast.Ident); ok {
				return tree{"setF", x.Name, m.Sel.Name, e}
			}
		}
		if x, ok := s.Lhs[0].(*ast.Ident); ok {
			if s.Tok == token.DEFINE || s.Tok == token.ASSIGN && x.Name == "_" {
				return tree{"decl", x.Name, "", e}
			}
			if s.Tok == token.ASSIGN {
				return tree{"set", x.Name, e}
			}
		}
	case *ast.ReturnStmt:
		if len(s.Results) == 1 {
			return tree{"ret", expr(s.Results[0])}
		}
	case *ast.BranchStmt:
		if s.Tok == token.CONTINUE && s.Label == nil {
			return tree{"cont"}
		}
	case *ast.BlockStmt:
		return tree{"block", block(s.List)}
	case *ast.ForStmt:
		if s.Init == nil && s.Cond == nil && s.Post == nil {
			return tree{"loop", block(s.Body.List)}
		}
	case *ast.IfStmt:
		no := tree{}
		switch b := s.Else.(type) {
		case *ast.BlockStmt:
			no = block(b.List)
		case *ast.IfStmt:
			no = tree{stmt(b)}
		}
		if s.Init == nil {
			return tree{"if", expr(s.Cond), block(s.Body.List), no}
		}
		// if y, ok := e.(T); ok {
		a, ok := s.Init.(*ast.AssignStmt)
		c, ok2 := s.Cond.(*ast.Ident)
		if !ok || !ok2 || c.Name != "ok" || a.Tok != token.DEFINE || len(a.Lhs) != 2 || len(a.Rhs) != 1 || a.Lhs[1].(*ast.Ident).Name != "ok" {
			break
		}
		of, ok := a.Rhs[0].(*ast.TypeAssertExpr)
		if !ok || of.Type == nil {
			break
		}
		t, _ := typ(of.Type)
		var y any
		if x := a.Lhs[0].(*ast.Ident).Name; x != "_" {
			y = x
		}
		return tree{"block", tree{tree{"if", tree{"isA", expr(of.X), tree{t}, y}, block(s.Body.List), no}}}
	case *ast.SwitchStmt:
		if s.Init == nil && s.Tag != nil {
			return cases(expr(s.Tag), s.Body, nil)
		}
	case *ast.ExprStmt:
		if c, ok := s.X.(*ast.CallExpr); ok {
			if f, ok := c.Fun.(*ast.Ident); ok && f.Name == "panic" {
				return tree{"run", expr(c)}
			}
		}
	case *ast.TypeSwitchStmt:
		if s.Init != nil {
			break
		}
		switch a := s.Assign.(type) {
		case *ast.ExprStmt:
			return cases(expr(a.X.(*ast.TypeAssertExpr).X), s.Body, nil)
		case *ast.AssignStmt:
			e := expr(a.Rhs[0].(*ast.TypeAssertExpr).X)
			// (in each case the name is the value)
			return cases(e, s.Body, tree{"decl", a.Lhs[0].(*ast.Ident).Name, "", e})
		}
	}
	return tree{"other", fmt.Sprintf("%T", s)}
}

func cases(e any, b *ast.BlockStmt, named tree) any {
	cs, last := tree{}, any(nil)
	for i, s := range b.List {
		c := s.(*ast.CaseClause)
		body := block(c.Body)
		if named != nil {
			body = append(tree{named}, body...)
		}
		if c.List != nil {
			cs = append(cs, tree{list(c.List, func(e ast.Expr) any { t, _ := typ(e); return tree{"id", t} }), body})
		} else if i != len(b.List)-1 {
			return tree{"other", "a default that isn't the last"}
		} else {
			last = body
		}
	}
	return tree{"switch", e, cs, last}
}

func function(text string) (any, error) {
	f, err := parser.ParseFile(token.NewFileSet(), "f.go", "package p\n"+text, parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	if len(f.Decls) != 1 {
		return tree{"other", "not one function"}, nil
	}
	d := f.Decls[0].(*ast.FuncDecl)
	if d.Recv != nil || d.Type.TypeParams != nil {
		return tree{"other", "a method, or one of any type"}, nil
	}
	ps := tree{}
	for _, p := range d.Type.Params.List {
		_, t := typ(p.Type)
		for _, x := range p.Names {
			ps = append(ps, tree{x.Name, t})
		}
	}
	return tree{d.Name.Name, ps, block(d.Body.List)}, nil
}

func main() {
	file, err := os.Open(os.Args[1])
	if err != nil {
		panic(err)
	}
	least, err := strconv.Atoi(os.Args[2])
	if err != nil {
		panic(err)
	}
	both, onlyUs, onlyGo, bad := 0, 0, 0, 0
	in := bufio.NewReader(file)
	for {
		l, err := in.ReadBytes('\n')
		if err != nil {
			break
		}
		var line struct {
			Text string
			Tree any
		}
		if err := json.Unmarshal(l, &line); err != nil {
			panic(err)
		}
		theirs, err := function(line.Text)
		switch {
		case line.Tree == nil && err == nil:
			onlyGo++
		case line.Tree == nil:
		case err != nil:
			// (the compiler refuses it)
			onlyUs++
		case !reflect.DeepEqual(line.Tree, theirs):
			bad++
			if bad <= 5 {
				a, _ := json.Marshal(line.Tree)
				b, _ := json.Marshal(theirs)
				fmt.Printf("two trees for\n%s\nleanto %s\nGo     %s\n", line.Text, a, b)
			}
		default:
			both++
		}
	}
	fmt.Printf("Go's parser reads %d functions as leanto does (%d only Go reads, %d only leanto)\n", both, onlyGo, onlyUs)
	if bad > 0 || both < least {
		os.Exit(1)
	}
}
