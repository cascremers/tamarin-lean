import Tamarin.Semantics
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let imports := (← getEnv).header.moduleNames
  for dep in imports do
    unless [`Init, `Std, `Lean].contains dep.getRoot || (`Tamarin.Semantics).isPrefixOf dep ||
        dep == `Tamarin.Semantics.Signature do
      throwError "The standalone semantics imports {dep}"

  -- Check every source under Semantics/, including modules added after this test was written.
  let file := System.FilePath.mk (← getFileName)
  let dir := (← IO.FS.realPath file).parent.get! / ".." / "Tamarin" / "Semantics"
  for path in ← dir.walkDir do
    if path.extension == some "lean" then
      let parts := (path.withExtension "").components.drop dir.components.length
      let mod := parts.foldl Name.str `Tamarin.Semantics
      unless imports.contains mod do
        throwError "The semantics entry point does not import {mod}"

namespace Tamarin.Semantics

example (_fact : Fact TheoryTerm) (f : FunctionSymbolName) : TheoryTerm := by
  fail_if_success exact Term.app _fact.name []
  exact Term.app f []

/-- An event at position one witnesses the formula at rational time one. -/
example {FreshValue PublicConstant : Type} [PubConst PublicConstant] (sig : Signature) (θ : Valuation FreshValue PublicConstant)
    (fa : Fact TheoryTerm) :
    Sat sig [fun a => a = fa.inst sig.equations θ.msg] θ (.ex (.time ⟨"i"⟩) (.action fa ⟨"i"⟩)) := by
  exact ⟨1, 1, rfl, ⟨Nat.le_refl 1, Nat.le_refl 1⟩, rfl⟩

section
variable {FN PN : Type} [PubConst PN] (sig : Signature)
variable (tr : Trace FN PN sig.equations) (θ : Valuation FN PN) (s t : TheoryTerm)

example : Sat sig tr θ (.eq s t) ↔ EqE sig.equations (s.inst θ.msg) (t.inst θ.msg) := Iff.rfl

-- Even a formula without equality requires a trace over the signature's equations.
variable (otherTrace : Trace FN PN [])
#check_failure Sat sig otherTrace θ .true
#check_failure Models sig otherTrace .true
end

end Tamarin.Semantics
