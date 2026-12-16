# Scratch tools of proofs-transcription-eq (kept when the session closed)

- `valex.sh outdir Mod…`: `leanto validate --verbose` per module, with time and peak memory (`peak.sh`, copied to `.lake/peak.sh`, which the dev container sees as `/work/.lake/peak.sh`).
- `count.sh dir`: unique Examples functions proved, over a `valex.sh` output directory.
- `dbg_on.py` / `dbg_off.py`: add / remove a temporary debug hook in Leanto/Validate.lean (lines marked `-- TEMP`): `LEANTO_DEBUG_FN=<fn>` prints each rung and its messages, `LEANTO_DEBUG_ALL` every verdict, `LEANTO_DEBUG_TAC` replaces the rungs of the debug function (FS, GS, NORM substituted).
- `dbgtac.sh Mod Fn 'tactic'`: runs one tactic on one function through that hook.
- `H.lean`: the scratch proof of forIn'_range (now in Correctness/Validate/Hints.lean).
