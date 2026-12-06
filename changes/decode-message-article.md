---
section: Fixed
---
- Decode errors said "a Event (an object with a \"tag\")"; they now use
  "an" before a vowel sound ("an Event", "a Unit"), in Lean's
  `Leanto.DecodeJson` and every language's codecs alike, and in Ruby's
  "expected a/an <Type>" argument errors (FRICTION F10).
