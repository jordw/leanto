package rt

import (
	"sync/atomic"
	"unicode/utf8"
	"unsafe"
)

// Chars is a list of characters: those of s, and then those of next. The zero
// value is empty; otherwise s is not. With a room, s is read from its end to its
// start, so that putting a character in front of the list is writing it after s,
// and reversing a list is reading the same s the other way.
type Chars struct {
	s    string
	next *Chars
	room *room
}

// room is where the text of a list that is read backwards can grow. The bytes
// up to used are in some list, and never change; a list that ends there can
// claim the ones after it, once.
type room struct {
	used  atomic.Int64
	b     []byte
	next  Chars
	small [32]byte
}

// noRoom is for a text that is read backwards and cannot grow.
var noRoom = func() *room { r := new(room); r.used.Store(-1); return r }()

func text(b []byte) string { return unsafe.String(unsafe.SliceData(b), len(b)) }

// IsEmpty reports whether l has no elements.
func (l Chars) IsEmpty() bool { return l.s == "" }

// Head is the first character of l, which is not empty.
func (l Chars) Head() rune {
	if c := l.s[0]; l.room == nil && c < utf8.RuneSelf {
		return rune(c)
	}
	return l.head()
}

// head is Head for a character that is not a single byte, or a list that is
// read from its end.
func (l Chars) head() rune {
	if l.room != nil {
		c, _ := utf8.DecodeLastRuneInString(l.s)
		return c
	}
	c, _ := utf8.DecodeRuneInString(l.s)
	return c
}

// Tail is l without its first character; l is not empty.
func (l Chars) Tail() Chars {
	if l.room == nil && l.next == nil && l.s[0] < utf8.RuneSelf {
		l.s = l.s[1:]
		return l
	}
	return l.tail()
}

func (l Chars) tail() Chars {
	if l.room != nil {
		_, n := utf8.DecodeLastRuneInString(l.s)
		l.s = l.s[:len(l.s)-n]
	} else {
		_, n := utf8.DecodeRuneInString(l.s)
		l.s = l.s[n:]
	}
	if l.s != "" {
		return l
	}
	if l.next == nil {
		return Chars{}
	}
	return *l.next
}

// ConsChar is the list of c, then l.
func ConsChar(c rune, l Chars) Chars {
	if r := l.room; r != nil {
		// l ends where the bytes in use end, unless it is a tail or was grown already
		if at := len(l.s); at+utf8.UTFMax <= len(r.b) && r.used.CompareAndSwap(int64(at), int64(at+utf8.RuneLen(c))) {
			l.s = text(r.b[:at+utf8.EncodeRune(r.b[at:], c)])
			return l
		}
	}
	return consNew(c, l)
}

// A text up to this many bytes is copied to where it has more room; a longer
// one is linked to.
const copied = 64

func consNew(c rune, l Chars) Chars {
	r := new(room)
	r.b = r.small[:]
	at := 0
	if l.room != nil && len(l.s) <= copied {
		if size := 4 * len(l.s); size > len(r.b) {
			r.b = make([]byte, size)
		}
		at = copy(r.b, l.s)
		l.room = r
	} else {
		if l.room != nil {
			r.b = make([]byte, min(4*len(l.s), 4096))
		}
		r.next = l
		l = Chars{room: r}
		if r.next.s != "" {
			l.next = &r.next
		}
	}
	at += utf8.EncodeRune(r.b[at:], c)
	r.used.Store(int64(at))
	l.s = text(r.b[:at])
	return l
}

// CharsOf is the list of cs.
func CharsOf(cs ...rune) Chars { return Chars{s: string(cs)} }

// StrChars is the characters of s.
func StrChars(s string) Chars { return Chars{s: s} }

// StrOfChars is the string of some characters.
func StrOfChars(l Chars) string {
	if l.next == nil && l.room == nil {
		return l.s
	}
	b := make([]byte, 0, l.bytes())
	for k := &l; k != nil; k = k.next {
		if k.room == nil {
			b = append(b, k.s...)
			continue
		}
		for s := k.s; s != ""; {
			_, n := utf8.DecodeLastRuneInString(s)
			b = append(b, s[len(s)-n:]...)
			s = s[:len(s)-n]
		}
	}
	return text(b)
}

func (l *Chars) bytes() int {
	n := 0
	for ; l != nil; l = l.next {
		n += len(l.s)
	}
	return n
}

// ReverseChars is l backwards.
func ReverseChars(l Chars) Chars {
	if l.s == "" {
		return l
	}
	if l.next != nil {
		return Chars{s: StrOfChars(l), room: noRoom}
	}
	if l.room != nil {
		return Chars{s: l.s}
	}
	return Chars{s: l.s, room: noRoom}
}

// ReverseCharsOnto is l backwards, then rest.
func ReverseCharsOnto(l, rest Chars) Chars {
	if l.s == "" {
		return rest
	}
	l = ReverseChars(l)
	if rest.s != "" {
		l.next = &rest
	}
	return l
}

// SliceOfChars is some characters as a slice.
func SliceOfChars(l Chars) []rune { return []rune(StrOfChars(l)) }
