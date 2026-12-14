---
section: Added
---
- Correctness: the TypeScript runtime's HashMap versions (`PMap.#own`, `PMap.edit`) are
  proved to give the new map and leave every older version's entries intact, and
  `mapInsert`, `mapErase`, `mapInsertMany`, `mapHas`, `mapGet`, `mapGetD`, `mapGetBoxed`,
  `mapAlter`, `mapModify` equal `Std.HashMap`'s operations (Correctness/Runtime/TSHashMap.lean,
  TSHashMapApi.lean). `ValueMap` and the UTF-8 position functions are not yet proved.
