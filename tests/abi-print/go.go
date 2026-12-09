// The exported declarations of one Go file (tests/abi.sh): exported functions,
// methods on exported types, exported types (their exported struct fields
// only), and exported variables and constants, printed without comments or
// bodies. Run as `go run tests/abi-print/go.go <file.go>`.
package main

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/printer"
	"go/token"
	"os"
	"unicode"
	"unicode/utf8"
)

func exported(name string) bool {
	r, _ := utf8.DecodeRuneInString(name)
	return unicode.IsUpper(r)
}

// exportedRecv: a method's receiver type (T or *T) is exported
func exportedRecv(recv *ast.FieldList) bool {
	t := recv.List[0].Type
	if star, ok := t.(*ast.StarExpr); ok {
		t = star.X
	}
	id, ok := t.(*ast.Ident)
	return ok && exported(id.Name)
}

// exportedFields keeps the struct fields that are exported, without comments
func exportedFields(fields *ast.FieldList) *ast.FieldList {
	out := &ast.FieldList{}
	for _, f := range fields.List {
		var names []*ast.Ident
		for _, n := range f.Names {
			if exported(n.Name) {
				names = append(names, n)
			}
		}
		if len(f.Names) == 0 {
			// an embedded field: kept if its type is exported
			t := f.Type
			if star, ok := t.(*ast.StarExpr); ok {
				t = star.X
			}
			if id, ok := t.(*ast.Ident); !ok || !exported(id.Name) {
				continue
			}
		} else if len(names) == 0 {
			continue
		}
		out.List = append(out.List, &ast.Field{Names: names, Type: f.Type})
	}
	return out
}

func show(fset *token.FileSet, node ast.Node) {
	cfg := printer.Config{Mode: printer.UseSpaces | printer.TabIndent, Tabwidth: 8}
	if err := cfg.Fprint(os.Stdout, fset, node); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	fmt.Println()
}

func main() {
	if len(os.Args) != 2 {
		fmt.Fprintln(os.Stderr, "usage: go run tests/abi-print/go.go <file.go>")
		os.Exit(2)
	}
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, os.Args[1], nil, 0)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	for _, decl := range f.Decls {
		switch d := decl.(type) {
		case *ast.FuncDecl:
			if !exported(d.Name.Name) || (d.Recv != nil && !exportedRecv(d.Recv)) {
				continue
			}
			show(fset, &ast.FuncDecl{Recv: d.Recv, Name: d.Name, Type: d.Type})
		case *ast.GenDecl:
			if d.Tok == token.IMPORT {
				continue
			}
			for _, spec := range d.Specs {
				switch s := spec.(type) {
				case *ast.TypeSpec:
					if !exported(s.Name.Name) {
						continue
					}
					typ := s.Type
					if st, ok := typ.(*ast.StructType); ok {
						typ = &ast.StructType{Fields: exportedFields(st.Fields)}
					}
					show(fset, &ast.GenDecl{Tok: d.Tok, Specs: []ast.Spec{&ast.TypeSpec{
						Name: s.Name, TypeParams: s.TypeParams, Assign: s.Assign, Type: typ,
					}}})
				case *ast.ValueSpec:
					var names []*ast.Ident
					for _, n := range s.Names {
						if exported(n.Name) {
							names = append(names, n)
						}
					}
					if len(names) == 0 {
						continue
					}
					show(fset, &ast.GenDecl{Tok: d.Tok, Specs: []ast.Spec{&ast.ValueSpec{
						Names: names, Type: s.Type, Values: s.Values,
					}}})
				}
			}
		}
	}
}
