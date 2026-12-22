import Lean

/-!
  `#tamarin_sources` records the active includes in the Lean file so that it can be checked
  without the original source tree. Each `("PATH", "TEXT")` entry supplies a file and each
  `("PATH")` entry supplies a directory needed to walk a path such as `a/../b.splib`.

  The command creates missing entries beneath a digest-named directory beside the Lean file.
  Existing files must match the recorded text. The theory reads its includes from this snapshot
  via `tamarin.includeDir`. The resulting statements refer to the model read from these texts.
-/

open Lean Elab Command

namespace TamarinDyLean.DSL

syntax (name := tamarinSources) "#tamarin_sources " str ("(" str (", " str)? ")")* : command

/-- A relative path without `..`, empty or `.` components. -/
def safeRelative (p : String) : Bool :=
  !(System.FilePath.mk p).isAbsolute && p != "" &&
    (p.splitOn "/").all fun c => c != "" && c != "." && c != ".."

@[command_elab tamarinSources] def elabTamarinSources : CommandElab := fun stx => do
  let some dir := stx[1].isStrLit? | throwUnsupportedSyntax
  unless safeRelative dir do
    throwErrorAt stx[1] m!"#tamarin_sources: `{dir}` is not a relative path below the file's folder"
  let fileDir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let base := fileDir / dir
  for p in stx[2].getArgs do
    let some rel := p[1].isStrLit? | throwUnsupportedSyntax
    unless safeRelative rel do
      throwErrorAt p[1] m!"#tamarin_sources: `{rel}` is not a relative path"
    let path := base / rel
    if p[2].getNumArgs == 0 then
      try IO.FS.createDirAll path
      catch e => throwErrorAt p[1] m!"#tamarin_sources: cannot create `{path}`: {e.toMessageData}"
      continue
    let some text := p[2][1].isStrLit? | throwUnsupportedSyntax
    if ← path.pathExists then
      let cur ← try IO.FS.readFile path
        catch e => throwErrorAt p[1] m!"#tamarin_sources: cannot read `{path}`: {e.toMessageData}"
      unless cur == text do
        throwErrorAt p[1] m!"#tamarin_sources: `{path}` differs from the text recorded here"
    else
      try
        if let some parent := path.parent then IO.FS.createDirAll parent
        -- a fresh name, then a rename: a reader never sees a partial file
        let tmp := System.FilePath.mk s!"{path}.{← IO.monoNanosNow}.part"
        IO.FS.writeFile tmp text
        IO.FS.rename tmp path
      catch e => throwErrorAt p[1] m!"#tamarin_sources: cannot write `{path}`: {e.toMessageData}"
      unless (← IO.FS.readFile path) == text do
        throwErrorAt p[1] m!"#tamarin_sources: `{path}` differs from the text recorded here"

end TamarinDyLean.DSL
