package rt

import (
	"strings"
	"unicode/utf8"
)

// JSONTokens is the pieces of JSON text (Leanto/Small/JsonText.lean), or "!" alone if
// a string is malformed.
func JSONTokens(text string) *List[string] {
	var first *List[string]
	end := &first
	add := func(s string) {
		*end = &List[string]{Head: s}
		end = &(*end).Tail
	}
	for i := 0; i < len(text); {
		j := i + 1
		switch c := text[i]; c {
		case '"':
			for j < len(text) && text[j] != '"' && text[j] != '\\' && text[j] >= ' ' {
				j++
			}
			s := text[i+1 : j]
			if j == len(text) || text[j] != '"' {
				if s, j = jsonString(text, i+1, j); j < 0 {
					return &List[string]{Head: "!"}
				}
			}
			add(`"`)
			add(s)
			j++
		case ' ', '\n', '\r', '\t':
		case ',', ':', '{', '}', '[', ']':
			add(text[i:j])
		default:
			if k := strings.IndexAny(text[j:], ",:{}[]\" \n\r\t"); k >= 0 {
				j += k
			} else {
				j = len(text)
			}
			add(text[i:j])
		}
		i = j
	}
	return first
}

// jsonString is the string that starts at start, of which the part before i
// is plain, and where its last quote is, or -1.
func jsonString(text string, start, i int) (string, int) {
	b := append(make([]byte, 0, i-start+16), text[start:i]...)
	for ; i < len(text); i++ {
		c := text[i]
		if c == '"' {
			return string(b), i
		}
		if c < ' ' {
			break
		}
		if c != '\\' {
			b = append(b, c)
			continue
		}
		if i++; i == len(text) {
			break
		}
		if k := strings.IndexByte(`"\/ntrbf`, text[i]); k >= 0 {
			b = append(b, "\"\\/\n\t\r\b\f"[k])
			continue
		}
		if text[i] != 'u' {
			break
		}
		r := hex4(text, i+1)
		i += 4
		if r >= 0xD800 && r < 0xDC00 && strings.HasPrefix(text[i+1:], `\u`) {
			if l := hex4(text, i+3); l >= 0xDC00 && l < 0xE000 {
				r = 0x10000 + (r-0xD800)<<10 + l - 0xDC00
				i += 6
			}
		}
		if !utf8.ValidRune(r) {
			break
		}
		b = utf8.AppendRune(b, r)
	}
	return "", -1
}

// hex4 is the value of the four hex digits at i, or -1.
func hex4(text string, i int) rune {
	if i+4 > len(text) {
		return -1
	}
	var r rune
	for _, c := range []byte(text[i : i+4]) {
		switch {
		case c >= '0' && c <= '9':
			r = 16*r + rune(c-'0')
		case c >= 'a' && c <= 'f':
			r = 16*r + rune(c-'a') + 10
		case c >= 'A' && c <= 'F':
			r = 16*r + rune(c-'A') + 10
		default:
			return -1
		}
	}
	return r
}

// JSONQuote is s as JSON text.
func JSONQuote(s string) string {
	b := append(make([]byte, 0, len(s)+2), '"')
	for i := 0; i < len(s); i++ {
		c := s[i]
		if k := strings.IndexByte("\"\\\n\t\r\b\f", c); c < ' ' || k >= 0 {
			if b = append(b, '\\'); k >= 0 {
				b = append(b, `"\ntrbf`[k])
			} else {
				b = append(b, 'u', '0', '0', '0'+c>>4, "0123456789abcdef"[c&15])
			}
			continue
		}
		b = append(b, c)
	}
	return string(append(b, '"'))
}
