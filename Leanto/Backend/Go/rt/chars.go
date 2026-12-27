package rt

import (
	"errors"
	"unicode/utf8"
)

// Chars is a list of characters: those of s, and then those of next. s is
// empty in the empty list alone. A string is such a list as it is, and a
// character is put in front of one by a cell that has only that character.
type Chars struct {
	s    string
	next *Chars
}

// ascii is the one-byte strings.
const ascii = "\x00\x01\x02\x03\x04\x05\x06\x07\x08\x09\x0a\x0b\x0c\x0d\x0e\x0f\x10\x11\x12\x13\x14\x15\x16\x17\x18\x19\x1a\x1b\x1c\x1d\x1e\x1f !\"#$%&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[\\]^_`abcdefghijklmnopqrstuvwxyz{|}~\x7f"

// MarshalText writes l as text: in JSON, a string.
func (l Chars) MarshalText() ([]byte, error) { return []byte(StrOfChars(l)), nil }

// UnmarshalText reads the characters of a text.
func (l *Chars) UnmarshalText(text []byte) error {
	if !utf8.Valid(text) {
		return errors.New("rt.Chars: the text is not UTF-8")
	}
	*l = StrChars(string(text))
	return nil
}

// IsEmpty reports whether l has no elements.
func (l Chars) IsEmpty() bool { return l.s == "" }

// Head is the first character of l, which is not empty.
func (l Chars) Head() rune {
	if c := l.s[0]; c < utf8.RuneSelf {
		return rune(c)
	}
	return l.head()
}

// head is Head for a character of more than one byte.
func (l Chars) head() rune {
	c, _ := utf8.DecodeRuneInString(l.s)
	return c
}

// Tail is l without its first character; l is not empty.
func (l Chars) Tail() Chars {
	if len(l.s) > 1 && l.s[0] < utf8.RuneSelf {
		l.s = l.s[1:]
		return l
	}
	return l.tail()
}

// tail is Tail for a character of more than one byte, or the last of s.
func (l Chars) tail() Chars {
	_, n := utf8.DecodeRuneInString(l.s)
	if n < len(l.s) {
		return Chars{l.s[n:], l.next}
	}
	if l.next == nil {
		return Chars{}
	}
	return *l.next
}

// follow is the list of what is in s, which is not empty, then l.
func follow(s string, l Chars) Chars {
	if l.s == "" {
		return Chars{s, nil}
	}
	next := new(Chars)
	*next = l
	return Chars{s, next}
}

// ConsChar is the list of c, then l.
func ConsChar(c rune, l Chars) Chars {
	if c < utf8.RuneSelf {
		return follow(ascii[c:c+1], l)
	}
	return follow(string(c), l)
}

// CharsOf is the list of cs.
func CharsOf(cs ...rune) Chars { return Chars{string(cs), nil} }

// StrChars is the characters of s.
func StrChars(s string) Chars { return Chars{s, nil} }

// bytes is how long the text of l is.
func (l Chars) bytes() int {
	n := len(l.s)
	for l.next != nil {
		l = *l.next
		n += len(l.s)
	}
	return n
}

// StrOfChars is the string of some characters.
func StrOfChars(l Chars) string {
	if l.next == nil {
		return l.s
	}
	b := make([]byte, 0, l.bytes())
	for l.next != nil {
		b = append(b, l.s...)
		l = *l.next
	}
	return string(append(b, l.s...))
}

// ReverseChars is l backwards.
func ReverseChars(l Chars) Chars { return ReverseCharsOnto(l, Chars{}) }

// ReverseCharsOnto is l backwards, then rest.
func ReverseCharsOnto(l, rest Chars) Chars {
	if l.s == "" {
		return rest
	}
	b := make([]byte, l.bytes())
	at := len(b)
	for l.s != "" {
		n := 1
		if l.s[0] >= utf8.RuneSelf {
			_, n = utf8.DecodeRuneInString(l.s)
		}
		at -= n
		copy(b[at:], l.s[:n])
		l = l.Tail()
	}
	return follow(string(b), rest)
}

// SliceOfChars is some characters as a slice.
func SliceOfChars(l Chars) []rune { return []rune(StrOfChars(l)) }

// IsStr tells whether s is valid UTF-8, as Lean's strings are.
func IsStr(s string) bool { return utf8.ValidString(s) }

// IsChar tells whether c is a character: not every rune is one.
func IsChar(c rune) bool { return c >= 0 && c <= 0x10FFFF && (c < 0xD800 || c > 0xDFFF) }

// HostStr is what a host function returned as a string, refused if it is not valid UTF-8.
func HostStr(s string) string {
	if !utf8.ValidString(s) {
		panic("a callback's result: expected a string of UTF-8")
	}
	return s
}

// HostChar is what a host function returned as a character, refused if it is not one.
func HostChar(c rune) rune {
	if c < 0 || c > 0x10FFFF || (c >= 0xD800 && c <= 0xDFFF) {
		panic("a callback's result: expected a character")
	}
	return c
}
