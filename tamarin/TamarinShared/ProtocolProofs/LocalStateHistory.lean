import TamarinShared.ProtocolProofs.StateProvenance

namespace Tamarin.Semantics.CausalPredecessor.LocalStateHistory

abbrev ruleAt (T : Theory) (n : Nat) := T.protocolAndDeductionRules.getD n freshRule
abbrev noFact : Fact TheoryTerm := ⟨"",false,[]⟩
abbrev input (T : Theory) (n : Nat) := (ruleAt T n).premises.getD 0 noFact
abbrev output (T : Theory) (n : Nat) := (ruleAt T n).conclusions.getD 0 noFact

/-- Select variables in the local facts on the path back to a process step. The
subsequent whole-theory producer check also covers replications and branches. -/
def views (T : Theory) (start stop : Nat) (xs : List Var) : List TermProjection :=
  let needed := (T.protocolAndDeductionRules.extract (start+1) stop).reverse.foldl (fun (names : List String) r =>
    if r.conclusions.any (fun f => names.contains f.name) then r.premises.map Fact.name ++ names else names)
    [(input T stop).name]
  let facts := (T.protocolAndDeductionRules.extract start stop).flatMap Rule.conclusions
  facts.filterMap fun f => do
    guard <| needed.contains f.name && !(["K","In","Out","Fr"] : List String).contains f.name
    let ids ← xs.mapM (fun v => f.args.idxOf? (.var v))
    pure ⟨f.name,f.persistent,ids.map KeyExpr.arg⟩

def checked (T : Theory) (start stop : Nat) (xs : List Var) :=
  let v := views T start stop xs
  StateProvenance.key ⟨.pub,.app⟩ v (output T start) == some (xs.map Term.var) &&
    StateProvenance.key ⟨.pub,.app⟩ v (input T stop) == some (xs.map Term.var) &&
    (T.protocolAndDeductionRules ++ [freshRule]).all (StateProvenance.check v [(ruleAt T start,output T start)])

variable {F P : Type} [PubConst P] {T : Theory} {ex : Execution F P T.sig.equations}

theorem earlier {i σ} (start stop : Nat) (xs : List Var) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (fire : Execution.Fired T ex i (ruleAt T stop) σ) (member : input T stop ∈ (ruleAt T stop).premises)
    (ok : checked T start stop xs = true) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j (ruleAt T start) τ ∧
      ∀ v ∈ xs, (τ v).cls T.sig.equations = (σ v).cls T.sig.equations := by
  obtain ⟨both,check⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨source,target⟩ := Bool.and_eq_true_iff.mp both
  let values := xs.map (fun v => (σ v).cls T.sig.equations)
  have held : StateProvenance.key (KeyExpr.classAlgebra F P _) (views T start stop xs) ((input T stop).inst _ σ) = some values := by
    rw [StateProvenance.key_inst,beq_iff_eq.mp target]
    simp only [values,Option.map_some,List.map_map,Function.comp_def,Term.inst_var]
  obtain ⟨ep,found,τ,j,before,g,same⟩ := StateProvenance.originIn (T := T) _ _ check valid fire _ member held
  obtain rfl := List.mem_singleton.mp found
  rw [StateProvenance.key_inst,beq_iff_eq.mp source] at same
  have eq := Option.some.inj same
  simp only [values,List.map_map,Function.comp_def,Term.inst_var] at eq
  exact ⟨j,τ,before,g,List.map_inj_left.mp eq⟩

end Tamarin.Semantics.CausalPredecessor.LocalStateHistory
