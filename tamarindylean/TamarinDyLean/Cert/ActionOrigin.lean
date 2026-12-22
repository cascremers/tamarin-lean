import TamarinDyLean.Cert.NatOrder

/-! Direct no-trace proofs in the checked trace model for claims with an
    action that cannot occur. An emitter's state premises must have
    producers. Its sibling actions satisfy all the original restrictions.
    A guarded application of symmetric decryption cannot be fresh. -/
open DY Tamarin Tamarin.Semantics TamarinDyLean
namespace Tamarin.Cert.OriginCheck

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor]
variable [ExecTrace.Def] [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
  [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact DFact))]
  [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance DFact))]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

/-- Every logged user action has a rule instance, its sibling actions,
    and a matching producer of each state premise. -/
theorem origin {T : Theory} (hd : TamarinDyLean.TraceDisjoint) {tr : ExecTrace}
    (hr : tr.Reachable T.transition)
    {i : Nat} {a : DFact}
    (ha : ActionAt tr i (.user a))
    (hc : ∀ r ∈ T.rules, ∀ (σ : Var → Bytes) (b : Nat),
      let env := r.env σ (freshVec b r.frVars.length)
      (∀ c ∈ r.actions, ActionAt tr i (.user (Rule.factE T.sig env c))) →
      (∀ p ∈ r.premises, p.name ≠ "Fr" → p.name ≠ "In" →
        ∃ s ∈ T.rules, ∃ τ : Var → Bytes, ∃ c, c ∈ s.conclusions ∧
          Rule.factE T.sig τ c = Rule.factE T.sig env p) →
      ∀ c ∈ r.actions, Rule.factE T.sig env c ≠ a) : False := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 ha
  obtain ⟨pre, r, σ, hs, hstep, hpos, rfl, hact⟩ := user_action_origin hes hri hmem
  obtain ⟨ru, hru, rfl⟩ := List.mem_map.mp hstep.mem
  change a ∈ ru.actions.map (Rule.factE T.sig (ru.env σ _)) at hact
  obtain ⟨c, hc', heq⟩ := List.mem_map.mp hact
  apply hc ru hru σ pre.length _ _ c hc' heq
  · intro c hc
    refine (actionAt_build hd es i _).2 ⟨_, hri, ?_⟩
    simp [Tamarin.Rule.instAt, mkInstance, Tamarin.Semantics.Rule.model]
    exact ⟨c, hc, rfl⟩
  · intro p hp hfr hin
    let pr := Rule.premE T.sig (ru.env σ (freshVec pre.length ru.frVars.length)) p
    have hm : pr ∈ (ru.model T.sig).prems σ (freshVec pre.length ru.frVars.length) :=
      List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hfr]⟩, rfl⟩
    obtain ⟨j,hj,hpr⟩ := List.getElem_of_mem hm
    have hj' : j < hs.length := by rw [hstep.checks.1]; exact hj
    have hz := List.getElem_mem (l:=((ru.model T.sig).prems σ (freshVec pre.length ru.frVars.length) |>.zip hs))
      (n:=j) (by simp only [List.length_zip]; exact Nat.lt_min.mpr ⟨hj,hj'⟩)
    rw [List.getElem_zip, hpr] at hz
    have stored := (hstep.prem _ hz).2
    have hfact : pr.fact = .user (Rule.factE T.sig (ru.env σ (freshVec pre.length ru.frVars.length)) p) := by
      simp only [pr, Rule.premE, ite_eq_right hin]
      split <;> rfl
    rw [show (pr, hs[j]).1.fact = _ from hfact] at stored
    obtain ⟨ps, s, τ, hs', k, hk, hstep', he, _⟩ := fact_origin hes stored
    obtain ⟨su, hsu, rfl⟩ := List.mem_map.mp hstep'.mem
    obtain ⟨c, hcm, hce⟩ := List.mem_map.mp (he ▸ List.getElem_mem hk :
      Rule.factE T.sig (ru.env σ (freshVec pre.length ru.frVars.length)) p ∈
        (su.conclusions.filter (fun f => f.name ≠ "Out")).map
          (Rule.factE T.sig (su.env τ (freshVec ps.length su.frVars.length))))
    exact ⟨su, hsu, _, c, (List.mem_filter.mp hcm).1, hce⟩
end Tamarin.Cert.OriginCheck

namespace Tamarin.Cert.OriginCheck
variable [Bytes.Def] [Bytes.Has AppF]

def decrypt (x k : Bytes) : Bytes :=
  match x.view? AppF with
  | some ⟨"senc", [m, k']⟩ => if k' = k then m else node "sdec" [x,k]
  | _ => node "sdec" [x,k]

theorem sdec_eq {sig : Signature}
    (hr : sig.rules = Signature.pairing.rules ++ Signature.symmetricEncryption.rules)
    (hc : sig.ac = []) (x k : Bytes) :
    app sig "sdec" [x,k] = decrypt x k := by
  have hr' : sig.rules =
      [⟨.app "fst" [.app "pair" [.var 0,.var 1]], .var 0⟩,
      ⟨.app "snd" [.app "pair" [.var 0,.var 1]], .var 1⟩,
      ⟨.app "sdec" [.app "senc" [.var 0,.var 1],.var 1], .var 0⟩] := hr
  simp (config := {decide := true}) [app, hr', hc, Equation.rewrite?, matchEquationTerms, matchEquationTerm]
  cases hv : x.view? AppF with
  | none => simp [decrypt, hv]
  | some v =>
    obtain ⟨f, xs⟩ := v
    by_cases h : f = "senc"
    · subst f
      match xs with
      | [] | [_] | _ :: _ :: _ :: _ =>
        simp [decrypt, hv, matchEquationTerms, matchEquationTerm, List.lookup]
      | [a,b] =>
        by_cases hbk : b = k <;>
          simp [decrypt, hv, matchEquationTerms, matchEquationTerm, instEquationTerm, List.lookup, hbk]
    · simp [decrypt, hv, h]

theorem senc_eq {sig : Signature}
    (hr : sig.rules = Signature.pairing.rules ++ Signature.symmetricEncryption.rules)
    (hc : sig.ac = []) (m k : Bytes) :
    app sig "senc" [m,k] = node "senc" [m,k] := by
  have hr' : sig.rules =
      [⟨.app "fst" [.app "pair" [.var 0,.var 1]], .var 0⟩,
      ⟨.app "snd" [.app "pair" [.var 0,.var 1]], .var 1⟩,
      ⟨.app "sdec" [.app "senc" [.var 0,.var 1],.var 1], .var 0⟩] := hr
  simp (config := {decide := true}) [app, hr', hc, Equation.rewrite?]

/-- The negation of the marker restriction holds precisely on cancelling
    inputs, for arbitrary values in the checked model. -/
theorem guard_iff {sig : Signature}
    (hr : sig.rules = Signature.pairing.rules ++ Signature.symmetricEncryption.rules)
    (hc : sig.ac = []) (x k : Bytes) :
    (x = app sig "senc" [app sig "sdec" [x,k],k]) ↔ (∃ m, x = node "senc" [m,k]) := by
  rw [senc_eq hr hc, sdec_eq hr hc]
  constructor
  · intro h; exact ⟨_,h⟩
  · rintro ⟨m, rfl⟩; simp [decrypt, node_view]

variable [Bytes.Has Literal.BytesPart.Functor]
theorem sdec_node {sig : Signature}
    (hr : sig.rules = Signature.pairing.rules ++ Signature.symmetricEncryption.rules)
    (hc : sig.ac = []) {x k : Bytes}
    (h : x ≠ appN sig "senc" [appN sig "sdec" [x,k],k]) :
    appN sig "sdec" [x,k] = node "sdec" [x,k] := by
  have dec : appN sig "sdec" [x,k] = app sig "sdec" [x,k] := by
    unfold appN; cases sig.nat <;> rfl
  have enc (m : Bytes) : appN sig "senc" [m,k] = app sig "senc" [m,k] := by
    unfold appN; cases sig.nat <;> rfl
  rw [enc, dec] at h
  rw [dec, sdec_eq hr hc]
  unfold decrypt
  split
  · rename_i m k' hv
    by_cases eq : k' = k
    · subst k'; exact False.elim (h ((guard_iff hr hc x k).mpr ⟨m,eq_node_of_view' hv⟩))
    · exact ite_eq_right eq
  · rfl

variable [Bytes.Has Random.BytesPart.Functor]
theorem sdec_not_fresh (hd : BytesDisjoint) {sig : Signature}
    (hr : sig.rules = Signature.pairing.rules ++ Signature.symmetricEncryption.rules)
    (hc : sig.ac = []) {x k : Bytes} {t s : Nat}
    (h : x ≠ appN sig "senc" [appN sig "sdec" [x,k],k]) :
    appN sig "sdec" [x,k] ≠ freshValue t s := by
  rw [sdec_node hr hc h]
  intro he
  have := congrArg (fun b => b.view? AppF) he
  simp [node_view, hd.app_rnd] at this

end Tamarin.Cert.OriginCheck


open Lean Elab Tactic in
/-- Discharge a negative existential from action origins and sibling actions.
    This only applies to an assertion expressed directly in the checked model. -/
elab "certify_origin_no_trace " T:ident L:ident : tactic => do
  let .defnInfo t ← getConstInfo (← resolveGlobalConstNoOverload T)
    | throwErrorAt T "expected a Tamarin theory declaration"
  unless t.value.isAppOfArity ``Tamarin.Semantics.Theory.mk 4 do
    throwErrorAt T "expected a Tamarin theory constructor"
  let defs := (Tamarin.SemanticsIff.listConsts (t.value.getArg! 1)).toArray.map mkIdent
  let res := (Tamarin.SemanticsIff.listConsts (t.value.getArg! 2)).toArray.map mkIdent
  let model := ← getCurrNamespace
  let hd := mkIdent (model ++ `bytes_disjoint)
  let ht := mkIdent (model ++ `trace_disjoint)
  let data := mkIdent (model ++ `theoryData)
  let sig := mkIdent (model ++ `sig)
  let iffThm := mkIdent (model ++ `semantics_iff)
  let hres := mkIdent (← mkFreshUserName `hres)
  let he := mkIdent (← mkFreshUserName `he)
  let splitOrigin ← `(tactic| simp (config := { decide := true }) [$data:ident, $T:ident,
    Rule.env, Rule.frVars, List.idxOf?_cons, Rule.factE, Term.evs, Term.ev, $[$defs:ident],*])
  let mkCond := fun (R : Ident) (name : Ident) => `(tactic| (
    have $name := $hres $R (by repeat' first | exact .head _ | refine .tail _ ?_)
    simp (config := {decide := true}) [$data:ident, $T:ident, $R:ident, Theory.formula, Formula.dsl,
      Formula.nfVars, Formula.nfVarsRec, Term.nfVars, nfSym, Term.ev, Term.evs, updEnv, updTime] at $name:ident))
  let nat ← res.mapM fun R => do
    let cond := mkIdent (← mkFreshUserName `restriction)
    let prep ← mkCond R cond
    `(tactic| (
       $prep:tactic
       exact Tamarin.Cert.NatOrder.irrefl $hd (sig := $sig) rfl ($cond _ _ $he)
         (by repeat' first | apply Tamarin.isNat_natPlus | apply Tamarin.isNat_natVal | decide)))
  let sdec ← res.mapM fun R => do
    let cond := mkIdent (← mkFreshUserName `restriction)
    let prep ← mkCond R cond
    `(tactic| (
       $prep:tactic
       exact Tamarin.Cert.OriginCheck.sdec_not_fresh $hd (sig := $sig) rfl rfl
          ($cond _ _ _ _ $he)))
  -- Resolve the roles from the emitting rules. The shared message may come
  -- from any position in the first emitter's fresh vector.
  let left := mkIdent (← mkFreshUserName `left)
  let right := mkIdent (← mkFreshUserName `right)
  let incompatible := fun (fresh other : Ident) => `(tactic| (
    refine Tamarin.Cert.OriginCheck.origin (T := $data) $ht h $fresh ?_
    $splitOrigin:tactic
    all_goals
      intros; intro heq
      erw [Tamarin.freshVec_get] at heq
      rw [← heq] at $other:ident
      refine Tamarin.Cert.OriginCheck.origin (T := $data) $ht h $other ?_
      $splitOrigin:tactic
      all_goals
        intro _ _ $he; intros
        first $[| $sdec:tactic]* | fail "no non-cancellation condition"))
  let cases ← #[(left,right), (right,left)].mapM fun (a,b) => incompatible a b
  evalTactic (← `(tactic| (
    intro hp
    obtain ⟨tr,h,-,$hres,hgoal⟩ := ($iffThm $L (by repeat' first | exact .head _ | refine .tail _ ?_)
      (by decide +kernel)).mp hp
    simp (config := { decide := true }) [$data:ident, $T:ident, $L:ident,
      Theory.formula, Formula.dsl, Formula.nfVars, Formula.nfVarsRec,
      Term.nfVars, nfSym, Term.ev, Term.evs, updEnv, updTime] at hgoal
    first
      | (obtain ⟨i, ha⟩ := hgoal
         refine Tamarin.Cert.OriginCheck.origin (T := $data) $ht h ha ?_
         $splitOrigin:tactic
         all_goals first
           | (intros; repeat' first | constructor | intro
              all_goals exact absurd (Tamarin.pub_inj (by assumption)) (by decide))
           | (intro _ _ $he heq
              rw [heq] at $he:ident
              first $[| $nat:tactic]* | fail "no contradictory order restriction"))
      | (try simp only [← exists_and_left, ← exists_and_right] at hgoal
         obtain ⟨_, _, _, $left, $right⟩ := hgoal
         first $[| $cases:tactic]* | fail "no incompatible action origins"))))
