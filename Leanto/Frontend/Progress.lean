import Lean
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-! What a long `gen` says while it works. -/
namespace Leanto.Frontend

/-- Progress, to the file that `SMALL_TIME` names: Lean holds a command's own output until it ends. -/
def smallLog (s : String) : IO Unit := do
  let some f ← IO.getEnv "SMALL_TIME" | return
  let h ← IO.FS.Handle.mk f .append
  let rss ← try
      let st ← IO.FS.readFile "/proc/self/status"
      pure ((st.splitOn "\n").find? (·.startsWith "VmRSS") |>.getD "")
    catch _ => pure ""
  h.putStrLn s!"{s} [{rss}]"
/-- Human progress on stderr during a long `gen` (flushed per line):
stdout stays machine-readable (`eval`), and the generated files are
unaffected. Mirrors the phase lines `smallLog` writes to SMALL_TIME.
Silent unless `LEANTO_VERBOSE` is set (to anything but `0`): a successful
gen then prints only its one summary line, while errors and warnings stay
visible. -/
def progress (s : String) : IO Unit := do
  if (← IO.getEnv "LEANTO_VERBOSE") == some "0" then return
  if (← IO.getEnv "LEANTO_VERBOSE").isNone then return
  let h ← IO.getStderr
  h.putStrLn s!"leanto: {s}"
  h.flush

/-- Milliseconds as `63.4s`, for progress lines. -/
def secs (ms : Nat) : String := s!"{ms / 1000}.{(ms % 1000) / 100}s"

end Leanto.Frontend
