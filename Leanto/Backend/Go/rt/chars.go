package rt

import (
	"sync/atomic"
	"unicode/utf8"
	"unsafe"
)

// Chars is a list of characters: those of s, and then those of x.next. The zero
// value is empty; otherwise s is not. A plain string is such a list with x nil,
// which is what the fast paths of Head and Tail look for.
type Chars struct {
	s string
	x *ext
}

// ext is what a list has besides its text: the list after the text, and the
// order of the text. With back, s is read from its end to its start, so that
// putting a character in front of the list is writing it after s, and reversing
// a list is reading the same s the other way.
type ext struct {
	used atomic.Int64   // the bytes of a room up to here are in some list, and never change; -1: none
	size int            // the room's bytes, 0 when it is not a room
	buf  unsafe.Pointer // the room's bytes
	next *Chars         // the list after s, if any
	back bool
}

// room is an ext with bytes, where the text of a list that is read backwards
// can grow. A list that ends where used says can claim the bytes after it, once.
type room struct {
	ext
	small [32]byte
}

// tied is an ext with the list after s.
type tied struct {
	ext
	rest Chars
}

// ascii is the one-byte strings.
const ascii = "\x00\x01\x02\x03\x04\x05\x06\x07\x08\x09\x0a\x0b\x0c\x0d\x0e\x0f\x10\x11\x12\x13\x14\x15\x16\x17\x18\x19\x1a\x1b\x1c\x1d\x1e\x1f !\"#$%&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[\\]^_`abcdefghijklmnopqrstuvwxyz{|}~\x7f"

// noRoom is for a text that is read backwards and cannot grow.
var noRoom = func() *ext { x := new(ext); x.back = true; x.used.Store(-1); return x }()

func text(b []byte) string { return unsafe.String(unsafe.SliceData(b), len(b)) }

// IsEmpty reports whether l has no elements.
func (l Chars) IsEmpty() bool { return l.s == "" }

// Head is the first character of l, which is not empty.
func (l Chars) Head() rune {
	if c := l.s[0]; l.x == nil && c < utf8.RuneSelf {
		return rune(c)
	}
	return l.head()
}

// head is Head for a character of more than one byte, or a list that is read from its end.
func (l Chars) head() rune {
	if l.x != nil && l.x.back {
		if c := l.s[len(l.s)-1]; c < utf8.RuneSelf {
			return rune(c)
		}
		c, _ := utf8.DecodeLastRuneInString(l.s)
		return c
	}
	c, _ := utf8.DecodeRuneInString(l.s)
	return c
}

// Tail is l without its first character; l is not empty.
func (l Chars) Tail() Chars {
	if l.x == nil && l.s[0] < utf8.RuneSelf {
		return Chars{s: l.s[1:]}
	}
	return l.tail()
}

func (l Chars) tail() Chars {
	if l.x != nil && l.x.back {
		n := 1
		if l.s[len(l.s)-1] >= utf8.RuneSelf {
			_, n = utf8.DecodeLastRuneInString(l.s)
		}
		l.s = l.s[:len(l.s)-n]
	} else {
		_, n := utf8.DecodeRuneInString(l.s)
		l.s = l.s[n:]
	}
	if l.s != "" {
		return l
	}
	if l.x == nil || l.x.next == nil {
		return Chars{}
	}
	return *l.x.next
}

// ConsChar is the list of c, then l.
func ConsChar(c rune, l Chars) Chars {
	if x := l.x; x != nil && x.back {
		// l ends where the bytes in use end, unless it is a tail or was grown already
		if at := len(l.s); at+utf8.UTFMax <= x.size && x.used.CompareAndSwap(int64(at), int64(at+utf8.RuneLen(c))) {
			b := unsafe.Slice((*byte)(x.buf), x.size)
			l.s = text(b[:at+utf8.EncodeRune(b[at:], c)])
			return l
		}
	}
	return consNew(c, l)
}

// A text up to this many bytes is copied to where it has more room; a longer
// one is linked to.
const copied = 64

func consNew(c rune, l Chars) Chars {
	if l.s == "" && c < utf8.RuneSelf {
		return Chars{s: ascii[c : c+1]} // a list of one character needs no room
	}
	r := new(room)
	b := r.small[:]
	r.back = true
	at := 0
	switch {
	case l.x != nil && l.x.back && len(l.s) <= copied:
		if size := 4 * len(l.s); size > len(b) {
			b = make([]byte, size)
		}
		at = copy(b, l.s)
		r.next = l.x.next
	case l.x == nil && len(l.s) <= copied:
		// a short text, read the other way
		if size := 4 * len(l.s); size > len(b) {
			b = make([]byte, size)
		}
		for s := l.s; s != ""; {
			_, n := utf8.DecodeRuneInString(s)
			at += copy(b[len(l.s)-at-n:], s[:n])
			s = s[n:]
		}
	default:
		if l.x != nil && l.x.back {
			b = make([]byte, min(4*len(l.s), 4096))
		}
		if l.s != "" {
			r.next = new(Chars)
			*r.next = l
		}
	}
	at += utf8.EncodeRune(b[at:], c)
	r.size, r.buf = len(b), unsafe.Pointer(unsafe.SliceData(b))
	r.used.Store(int64(at))
	return Chars{s: text(b[:at]), x: &r.ext}
}

// CharsOf is the list of cs.
func CharsOf(cs ...rune) Chars { return Chars{s: string(cs)} }

// StrChars is the characters of s.
func StrChars(s string) Chars { return Chars{s: s} }

// StrOfChars is the string of some characters.
func StrOfChars(l Chars) string {
	if l.x == nil || l.x.next == nil && !l.x.back {
		return l.s
	}
	b := make([]byte, 0, l.bytes())
	for k := &l; k != nil; {
		if k.x == nil || !k.x.back {
			b = append(b, k.s...)
		} else {
			for s := k.s; s != ""; {
				_, n := utf8.DecodeLastRuneInString(s)
				b = append(b, s[len(s)-n:]...)
				s = s[:len(s)-n]
			}
		}
		if k.x == nil {
			break
		}
		k = k.x.next
	}
	return text(b)
}

func (l Chars) bytes() int {
	n := len(l.s)
	for l.x != nil && l.x.next != nil {
		l = *l.x.next
		n += len(l.s)
	}
	return n
}

// ReverseChars is l backwards.
func ReverseChars(l Chars) Chars {
	if l.s == "" {
		return l
	}
	if l.x == nil {
		return Chars{s: l.s, x: noRoom}
	}
	if l.x.next != nil {
		return Chars{s: StrOfChars(l), x: noRoom}
	}
	if l.x.back {
		return Chars{s: l.s}
	}
	return Chars{s: l.s, x: noRoom}
}

// ReverseCharsOnto is l backwards, then rest.
func ReverseCharsOnto(l, rest Chars) Chars {
	if l.s == "" {
		return rest
	}
	l = ReverseChars(l)
	if rest.s != "" {
		t := &tied{rest: rest}
		t.back, t.next = l.x != nil, &t.rest
		t.used.Store(-1)
		l.x = &t.ext
	}
	return l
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
