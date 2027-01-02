package rt

import (
	"encoding/json"
	"testing"
)

// A list of characters is written as the string that has them, however it was
// made, and read back as itself.
func TestCharsAsJSON(t *testing.T) {
	for _, s := range []string{"", "a", "42", "é\u0000\"\\\n", "日本語 😀", "<&>\u2028"} {
		cells := Chars{}
		for i := len([]rune(s)); i > 0; i-- {
			cells = ConsChar([]rune(s)[i-1], cells)
		}
		want, _ := json.Marshal(map[string]string{"C": s})
		for _, l := range []Chars{StrChars(s), cells} {
			text, err := json.Marshal(struct{ C Chars }{l})
			if err != nil || string(text) != string(want) {
				t.Fatalf("%s, not %s (%v)", text, want, err)
			}
			var back struct{ C Chars }
			if err := json.Unmarshal(text, &back); err != nil || StrOfChars(back.C) != s {
				t.Fatalf("%s reads as %q (%v)", text, StrOfChars(back.C), err)
			}
		}
	}
	var l Chars
	if json.Unmarshal([]byte(`[1]`), &l) == nil || json.Unmarshal([]byte(`3`), &l) == nil || l.UnmarshalText([]byte{0xff}) == nil {
		t.Error("what is no string is read as characters")
	}
}
