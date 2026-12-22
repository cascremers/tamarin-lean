import TamarinDyLean.Semantics.NatSubterm
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin

/-!
# Certifying order properties of natural numbers

For a proof using natural variables the exporter can return only a verdict
and a fragment diagnostic. Reconstruct a proof in the checked DyLean model
in this case. The public statement is still the original lemma on the
original theory via `#tamarin_model_correspondence`.

A number can only have a smaller number as a subterm. To exclude a number
at a particular action, inspect every rule producing that action, including
any other actions enforced by the rule and forbidden by a restriction.
No external assertion about the sort or origin of an action is used.
-/

open DY Tamarin Tamarin.Semantics TamarinDyLean

namespace Tamarin.Cert.NatOrder

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor]

variable {sig : Signature}

theorem irrefl (hd : BytesDisjoint) (hnat : sig.nat = true) {a : Bytes}
    (h : subtermOf sig a a) (ha : isNat a = true) : False := by
  obtain ⟨m, n, hm, hn, hlt⟩ := smaller_of_nat_subterm hd.app_lit hnat h ha
  rw [hm] at hn
  cases hn
  exact Nat.lt_irrefl _ hlt

theorem leftNat (hd : BytesDisjoint) (hnat : sig.nat = true) {a b : Bytes}
    (h : subtermOf sig a b) (hb : isNat b = true) : isNat a = true := by
  obtain ⟨_, _, hm, _, _⟩ := smaller_of_nat_subterm hd.app_lit hnat h hb
  simp [isNat, hm]

omit [Bytes.Has Random.BytesPart.Functor] in
theorem total (hnat : sig.nat = true) {a b : Bytes}
    (ha : isNat a = true) (hb : isNat b = true) :
    subtermOf sig a b ∨ subtermOf sig b a ∨ a = b := by
  obtain ⟨m, hm, rfl⟩ := isNat_iff.mp ha
  obtain ⟨n, hn, rfl⟩ := isNat_iff.mp hb
  have lt {i j : Nat} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : i < j) :
      subtermOf sig (natVal i) (natVal j) := by
    unfold subtermOf
    simp only [hnat, ↓reduceIte]
    split <;> exact .nat (natOf?_natVal hi) (natOf?_natVal hj) h
  rcases Nat.lt_trichotomy m n with h | rfl | h
  · exact .inl (lt hm hn h)
  · exact .inr (.inr rfl)
  · exact .inr (.inl (lt hn hm h))

theorem notNode (hd : BytesDisjoint) {f : String} {args : List Bytes}
    (h : isNat (node f args) = true) : False := by
  simp [isNat, natOf?, hd.lit_node] at h

variable [ExecTrace.Def] [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
  [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact DFact))]
  [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance DFact))]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

/-- Cases for a user action, keeping all of the same step's actions available
    to instantiate the restrictions. -/
theorem origin {T : Theory} (hd : TamarinDyLean.TraceDisjoint) {tr : ExecTrace}
    (hr : tr.Reachable T.transition)
    {i : Nat} {a : DFact}
    (ha : ActionAt tr i (.user a))
    (hc : ∀ r ∈ T.rules, ∀ env : Var → Bytes,
      (∀ c ∈ r.actions, ActionAt tr i (.user (Rule.factE T.sig env c))) →
      ∀ c ∈ r.actions, Rule.factE T.sig env c ≠ a) : False := by
  obtain ⟨r, σ, b, hr, _, hm, hall⟩ := action_siblings hd hr ha
  obtain ⟨ru, hru, rfl⟩ := List.mem_map.mp hr
  change a ∈ ru.actions.map (Rule.factE T.sig (ru.env σ _)) at hm
  obtain ⟨c, hc', heq⟩ := List.mem_map.mp hm
  apply hc ru hru _ _ c hc' heq
  exact fun c hc => hall _ (List.mem_map.mpr ⟨c, hc, rfl⟩)

end Tamarin.Cert.NatOrder

open Lean Elab Tactic in
/-- Inside the generated model, reduce the lemma to the checked model's
    statement. Solve the order fragment directly, or examine all action
    origins under the original restrictions. A failure leaves no theorem. -/
elab "certify_nat_order " T:ident L:ident : tactic => do
  let .defnInfo t ← getConstInfo (← resolveGlobalConstNoOverload T)
    | throwErrorAt T "expected a Tamarin theory declaration"
  unless t.value.isAppOfArity ``Tamarin.Semantics.Theory.mk 4 do
    throwErrorAt T "expected a Tamarin theory constructor"
  let defs := (Tamarin.SemanticsIff.listConsts (t.value.getArg! 1) ++
    Tamarin.SemanticsIff.listConsts (t.value.getArg! 2)).toArray.map mkIdent
  let model := ← getCurrNamespace
  let hd := mkIdent (model ++ `bytes_disjoint)
  let ht := mkIdent (model ++ `trace_disjoint)
  let data := mkIdent (model ++ `theoryData)
  let sig := mkIdent (model ++ `sig)
  let iffThm := mkIdent (model ++ `semantics_iff)
  evalTactic (← `(tactic| (
    apply ($iffThm $L (by repeat' first | exact .head _ | refine .tail _ ?_) (by decide +kernel)).mpr
    intro tr h _ hres
    simp (config := { decide := true }) only [Theory.formula, $L:ident, Formula.dsl, Term.ev, updEnv,
      updTime, List.map_cons, List.map_nil, ↓reduceIte]
    repeat' first | split | intro
    all_goals first
      | exact Tamarin.Cert.NatOrder.irrefl $hd (sig := $sig) rfl (by assumption) (by assumption)
      | refine Tamarin.Cert.NatOrder.total (sig := $sig) rfl ?_ ?_ <;> with_reducible assumption
      | refine Tamarin.Cert.NatOrder.origin $ht h (by assumption) ?_
    all_goals
      try have hn := Tamarin.Cert.NatOrder.leftNat $hd (sig := $sig) rfl
            (by assumption) (by assumption)
      simp (config := { decide := true }) [$data:ident, $T:ident,
        Rule.factE, Term.evs, Term.ev, Theory.restrictionsHold, Theory.formula,
        Formula.dsl, updEnv, updTime, $[$defs:ident],*] at hres ⊢
      first
        | grind only
        | (repeat intro); subst_vars; exact Tamarin.Cert.NatOrder.notNode $hd (by assumption))))
