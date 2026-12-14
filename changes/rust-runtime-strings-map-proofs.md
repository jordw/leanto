---
section: Added
---
- Proofs that the Rust runtime's string functions (`is_char_boundary`, `get`, `prev`, slicing, `find`, `rev_find`, `find_str`, `contains`, `intercalate`) and `Map` iteration and bulk operations (`size`, `key_list`, `to_list`, `all`, `any`, `filter`, `inter`, `diff`, `union`, set forms) equal Lean's (`Correctness/Runtime/RustStr.lean`, `RustMap.lean`). `str_replace`, `str_split_on` and `TreeMap` are not yet proved.
