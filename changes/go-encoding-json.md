---
section: Breaking
---
- Go: `encoding/json` now writes and reads exactly the JSON codecs' format
  (FRICTION F6). Every generated type with a codec has `MarshalJSON` and
  `UnmarshalJSON` methods that call `<Type>Codec()`: Lean-name keys, Nat and
  Int as strings, unions with `"tag"`, maps as the codec writes them, and a
  nil union inside a value is an error, not `null`. A union's methods are on
  its constructor structs (a constructor struct writes the whole union value,
  `"tag"` included, and reads only its own constructor). A generic type's
  methods refuse with an error naming its codec, which needs the type
  arguments' codecs. Struct fields carry `json:"<key>"` tags with the codec's
  keys (ASCII keys encoding/json can spell).
  **Migration:** code that called `json.Marshal` on generated values got
  Go field names (`"ID"`), `{}` for enums and `null` for nil unions; it now
  gets the codec's JSON (`"id"`, `"basic"`) or an error. Use
  `json.RawMessage` and the codec to decode a bare union (an interface)
  value, or a slice or map of them, from a host struct. A Lean field named
  `marshalJSON`/`unmarshalJSON` leaves its type without these methods
  (`leanto gen` warns).
