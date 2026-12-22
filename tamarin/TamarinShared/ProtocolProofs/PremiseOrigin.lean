import TamarinShared.ProtocolProofs.FiringOrigin

namespace Tamarin.Semantics

variable {F P : Type} [PubConst P] {T : Theory}

/-- Each rule producing the premise records a named action with the same
arguments. Recover that record and its strict precedence in the trace. -/
theorem FiringAt.priorMirror {tr : Trace F P T.sig.equations} {t r σ}
    (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (source : String)
    (check : (T.producers p.name).all (fun ep =>
      ep.1.actions.contains ⟨source,false,ep.2.args⟩) = true) :
    ∃ prior, tr.actionOccursAt ⟨source,false,(p.inst T.sig.equations σ).args⟩ prior ∧ prior < t := by
  obtain ⟨ep, he, τ, prior, earlier, init, same⟩ := fire.origin p hp
  have observed := init.action _ (List.contains_iff_mem.mp (List.all_eq_true.mp check ep he))
  have args := congrArg (fun f : GFact F P T.sig.equations => f.args) same
  exact ⟨prior,args ▸ observed,earlier⟩

def publicArgument (p : Fact TheoryTerm) (i : Nat) : Option String := do
  let .pub label ← p.args[i]? | none
  return label

private theorem publicArgument_sound {p : Fact TheoryTerm} {i : Nat} {s : String}
    (label : publicArgument p i = some s) (E : List Equation) (θ : GSubst F P) :
    (p.inst E θ).args[i]? = some (Msg.cls E (.pub (PubConst.const s) : Msg F P)) := by
  unfold publicArgument at label
  cases h : p.args[i]? with
  | none => simp [h] at label
  | some a =>
    cases a <;> simp [h] at label
    subst s
    simp [Fact.inst, List.getElem?_map, h, Term.inst_pub]

theorem FiringAt.allowedLabel {tr : Trace F P T.sig.equations} {t r σ}
    (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (i : Nat) (labels : List String)
    (check : (T.producers p.name).all (fun ep => (publicArgument ep.2 i).any labels.contains) = true) :
    ∃ s ∈ labels, (p.inst T.sig.equations σ).args[i]? = some (Msg.cls T.sig.equations (.pub (PubConst.const s) : Msg F P)) := by
  obtain ⟨ep, he, τ, _, _, _, same⟩ := fire.origin p hp
  have ok := List.all_eq_true.mp check ep he
  cases h : publicArgument ep.2 i with
  | none => simp [h] at ok
  | some s =>
    refine ⟨s, ?_, same ▸ publicArgument_sound h _ τ⟩
    simpa [h] using ok

theorem FiringAt.distinctLabels {tr : Trace F P T.sig.equations} {t r σ}
    (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (i j : Nat)
    (inj : ∀ a b, Msg.cls T.sig.equations (.pub (PubConst.const a) : Msg F P) = Msg.cls _ (.pub (PubConst.const b)) → a = b)
    (check : (T.producers p.name).all (fun ep => (publicArgument ep.2 i).any (fun a =>
      (publicArgument ep.2 j).any (fun b => a != b))) = true) : (p.inst T.sig.equations σ).args[i]? ≠ (p.inst T.sig.equations σ).args[j]? := by
  obtain ⟨ep, he, τ, _, _, _, same⟩ := fire.origin p hp
  have ok := List.all_eq_true.mp check ep he
  cases hi : publicArgument ep.2 i with
  | none => simp [hi] at ok
  | some a =>
    cases hj : publicArgument ep.2 j with
    | none => simp [hi,hj] at ok
    | some b =>
      have ne : a ≠ b := by simpa [hi,hj] using ok
      rw [← same, publicArgument_sound hi, publicArgument_sound hj]
      exact fun eq => ne (inj _ _ (Option.some.inj eq))

end Tamarin.Semantics
