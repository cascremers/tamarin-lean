import TamarinShared.Equations.Identities

/-! Verification of equation schemas in a backend rewrite table. Variables are
frozen while checking a schema and may subsequently receive any ground terms. -/
namespace Tamarin.Replay.Algebra

open Tamarin.Semantics

private abbrev Frozen := Semantics.Msg Nat Empty

private def includes (E rs : List Equation) : Bool := rs.all E.contains

private theorem includes_sound {E rs : List Equation} (h : includes E rs = true) :
    ∀ r ∈ rs, r ∈ E := by
  intro r hr
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h r hr)

private def binaryProducts : Frozen → Bool
  | .fresh _ => true
  | .pub x => nomatch x
  | .app f args => (f != "mult" || args.length == 2) && args.all binaryProducts

private theorem binary_sound (m : Frozen) (h : binaryProducts m = true) : m.DHBinary := by
  induction m using Semantics.Msg.ind with
  | hfresh => constructor
  | hpub x => exact nomatch x
  | happ f args ih =>
    simp only [binaryProducts, Bool.and_eq_true] at h
    apply Semantics.Term.DHBinary.app
    · rintro rfl; simpa using h.1
    · intro a ha; exact ih a ha (List.all_eq_true.mp h.2 a ha)

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

private theorem thaw_eq {E : List Equation} (θ : Nat → Semantics.Msg FN PN) {t u : Frozen}
    (h : EqE E t u) : EqE E (t.thaw θ) (u.thaw θ) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | step hs =>
    induction hs with
    | root hr σ =>
      rw [EquationTerm.thaw_inst, EquationTerm.thaw_inst]
      exact .step (.root hr _)
    | arg f pre post _ ih =>
      simpa [Semantics.Term.thaw_app] using EqE.congr_arg f (pre.map (Semantics.Term.thaw θ)) (post.map (Semantics.Term.thaw θ)) ih

private def groupIdentity (r : Equation) : Bool := Id.run do
  let a := EquationTerm.inst frz r.lhs
  let b := EquationTerm.inst frz r.rhs
  return binaryProducts a && binaryProducts b &&
    decide ((a.dhPN.1 ++ b.dhPN.2).Perm (b.dhPN.1 ++ a.dhPN.2))

private theorem group_sound {E : List Equation} (he : includes E dhEquations = true)
    {r : Equation} (h : groupIdentity r = true) : EqE E (r.lhs.inst frz) (r.rhs.inst frz) := by
  change (_ && _ && decide _) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have laws := includes_sound he
  exact (EqE.dhPN laws (binary_sound _ h.1.1)).trans
    ((EqE.quot_perm laws h.2).trans (EqE.dhPN laws (binary_sound _ h.1.2)).symm)

/-- The third cancellation rule makes the oriented table coherent modulo AC.
Its local proof uses only associativity, commutativity, the unit and self-cancellation. -/
def cancelRule (f : FunctionSymbolName) : Equation :=
  ⟨.app f [.var 0, .app f [.var 0, .var 1]], .var 1⟩

private def selfRule? (r : Equation) : Option (FunctionSymbolName × FunctionSymbolName) :=
  match r.lhs, r.rhs with
  | .app f [.var i, .var j], .app unit [] => if i = j then some (f, unit) else none
  | _, _ => none

private def cancelChecks (E : List Equation) (r : Equation) : Bool :=
  E.any fun q => (selfRule? q).any fun (f, unit) =>
    includes E ({name := f, unit := some unit} : ACSym).eqs && (cancelRule f).subsumes r

private theorem cancel_sound {E : List Equation} {f unit : FunctionSymbolName}
    (h : includes E ({name := f, unit := some unit} : ACSym).eqs = true)
    (θ : Nat → Frozen) : EqE E ((cancelRule f).lhs.inst θ) ((cancelRule f).rhs.inst θ) := by
  let laws := includes_sound h
  simp only [cancelRule, EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil]
  exact (EqE.sum_assoc laws (θ 0) (θ 0) (θ 1)).trans ((EqE.sum2 f
    (EqE.sum_self laws (e := unit) rfl _) (.refl _)).trans
      ((EqE.sum_comm laws _ _).trans (EqE.sum_unit laws rfl _)))

private def emRight : Equation :=
  ⟨.app "em" [.var 0, .app "pmult" [.var 1, .var 2]], .app "exp" [.app "em" [.var 0, .var 2], .var 1]⟩

private theorem emRight_sound {E : List Equation} (h : includes E bpEquations = true)
    (θ : Nat → Frozen) : EqE E (emRight.lhs.inst θ) (emRight.rhs.inst θ) := by
  let laws := includes_sound h
  simp only [emRight, EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil]
  exact (EqE.bp_comm laws (θ 0) (.app "pmult" [θ 1, θ 2])).trans ((EqE.bp_em laws (θ 1) (θ 2) (θ 0)).trans
    (EqE.exp2 (EqE.bp_comm laws _ _) (.refl _)))

/-- Match arbitrary variable numbering and check completion rules, including
the group identities used by the backend's oriented DH presentation. -/
def schemaChecks (E : List Equation) (r : Equation) : Bool :=
  E.any (fun q => q.subsumes r) || (includes E dhEquations && groupIdentity r) ||
    cancelChecks E r ||
    (includes E bpEquations && emRight.subsumes r) || r.followsK E

theorem schema_sound {E : List Equation} {r : Equation} (h : schemaChecks E r = true)
    (θ : Nat → Semantics.Msg FN PN) : EqE E (r.lhs.inst θ) (r.rhs.inst θ) := by
  have instanceOf {q : Equation} (hs : q.subsumes r = true)
      (sound : ∀ σ : Nat → Frozen, EqE E (q.lhs.inst σ) (q.rhs.inst σ)) :
      EqE E (r.lhs.inst frz) (r.rhs.inst frz) := by
    obtain ⟨σ, hl, hr⟩ := Equation.subsumes_spec hs
    rw [← hl, ← hr]; exact sound σ
  simp only [schemaChecks, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h
  rcases h with ((((⟨q, hq, hs⟩ | h) | h) | h) | h)
  · simpa [EquationTerm.thaw_frz] using thaw_eq θ (instanceOf hs (fun σ => .step (.root hq σ)))
  · simpa [EquationTerm.thaw_frz] using thaw_eq θ (group_sound h.1 h.2)
  · obtain ⟨q, _, hit⟩ := List.any_eq_true.mp h
    obtain ⟨⟨f, unit⟩, _, hit⟩ := (Option.any_eq_true ..).mp hit
    obtain ⟨laws, hs⟩ := Bool.and_eq_true_iff.mp hit
    simpa [EquationTerm.thaw_frz] using thaw_eq θ (instanceOf hs (cancel_sound laws))
  · simpa [EquationTerm.thaw_frz] using thaw_eq θ (instanceOf h.2 (emRight_sound h.1))
  · exact Equation.eqE_of_followsK h (fun _ h => h) _

end Tamarin.Replay.Algebra
