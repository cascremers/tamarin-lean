/-
  Distinct string literals, cheaply (decision D224).

  A generated theory states that its rule names are distinct (`rule_names_nodup`), and the
  term kit that its symbols are (`Sym.ne_f_g`). `decide` proves `"a" ≠ "b"` by evaluating
  `String.decEq`, in the elaborator and again in the kernel: a few milliseconds per pair, and
  `k (k - 1) / 2` pairs for `k` rule names (178 rules: 15753 pairs).

  Lean's library has a cheaper route (`Init/Data/String/Basic.lean`): the kernel computes a
  number `String.Internal.code s` for each literal once (`String.Internal.code_ofList`, linear
  in its length), and two literals with different numbers differ
  (`String.Internal.ne_of_code`, one comparison of two numerals). `tamarin_nodup_strings`
  proves `List.Nodup [s₁, …, sₖ]` for distinct string literals this way: one code per
  literal, shared by all its pairs, and one comparison per pair. `tamarin_string_ne` proves
  `s₁ ≠ s₂` (or `¬ s₁ = s₂`) for two distinct literals by `String.Internal.ofList_ne_ofList`,
  the proof of `simp`'s `String.reduceNe`, without `simp`.
-/
import Lean.Elab.Tactic.Basic
import Lean.Meta.StringLitProof

namespace Tamarin

theorem nodup_cons_of_forall_ne {α : Type} {a : α} {l : List α} (h : ∀ b ∈ l, a ≠ b)
    (hl : l.Nodup) : (a :: l).Nodup :=
  List.Pairwise.cons h hl

theorem forall_ne_nil {α : Type} (a : α) : ∀ b ∈ ([] : List α), a ≠ b :=
  fun _ h => nomatch h

theorem forall_ne_cons {α : Type} {a b : α} {l : List α} (h : a ≠ b) (hl : ∀ c ∈ l, a ≠ c) :
    ∀ c ∈ b :: l, a ≠ c := by
  intro c hc
  cases hc with
  | head => exact h
  | tail _ hm => exact hl c hm

open Lean Meta Elab Tactic

/-- The cells of a list literal of strings: each suffix `sᵢ :: …` with its literal `sᵢ`. A
    literal of 64 elements or more is elaborated with `let`s (`Init/Data/List/Notation.lean`),
    which are instantiated here. -/
partial def strCells (e : Expr) : MetaM (Option (List (String × Expr))) := do
  if let .letE _ _ v b _ := e.consumeMData then return ← strCells (b.instantiate1 v)
  match_expr e.consumeMData with
  | List.cons _ h t =>
    let .lit (.strVal s) := h.consumeMData | return none
    let some rest ← strCells t | return none
    return some ((s, e) :: rest)
  | List.nil _ => return some []
  | _ => return none

/-- `List.Nodup [s₁, …, sₖ]` for distinct string literals `sᵢ` (D224): one code per literal
    (`String.Internal.code_ofList`), one numeral comparison per pair
    (`String.Internal.ne_of_code`). -/
elab "tamarin_nodup_strings" : tactic => liftMetaFinishingTactic fun g => do
  let ty ← instantiateMVars (← g.getType)
  let_expr List.Nodup _ l := ty.consumeMData
    | throwError "tamarin_nodup_strings: the goal is not `List.Nodup [s₁, …, sₖ]`"
  let some cells ← strCells l
    | throwError "tamarin_nodup_strings: the list is not a list literal of strings"
  let strs := cells.map (·.1)
  if strs.eraseDups.length != strs.length then
    throwError "tamarin_nodup_strings: the strings are not distinct"
  let str := mkConst ``String
  let falseRefl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)
  let codes := strs.map Lean.Meta.mkStringLitCodeProof
  -- The hypotheses `hᵢ : code sᵢ = nᵢ`, as the binders of a function applied to their proofs,
  -- so that the kernel computes each code once.
  let decls : Array (Name × Expr) := ((strs.zip codes).mapIdx fun i (s, (n, _)) =>
    (Name.mkSimple s!"h{i}", mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat)
      (mkApp (mkConst ``String.Internal.code) (mkStrLit s)) n)).toArray
  let body ← withLocalDeclsDND decls fun hs => do
    let arr := (cells.zip codes).toArray
    let k := arr.size
    -- `nodup` of the suffix from `i` on, built from the end.
    let mut nodup := mkApp (mkConst ``List.nodup_nil [0]) str
    for i' in [0:k] do
      let i := k - 1 - i'
      let ((sᵢ, _), (nᵢ, _)) := arr[i]!
      let litᵢ := mkStrLit sᵢ
      let tailᵢ := if i + 1 < k then arr[i + 1]!.1.2 else mkApp (mkConst ``List.nil [0]) str
      -- `∀ b ∈ tailᵢ, sᵢ ≠ b`, built from the end of `tailᵢ`.
      let mut fa := mkApp2 (mkConst ``Tamarin.forall_ne_nil) str litᵢ
      for j' in [0:k - i - 1] do
        let j := k - 1 - j'
        let ((sⱼ, _), (nⱼ, _)) := arr[j]!
        let litⱼ := mkStrLit sⱼ
        let tailⱼ := if j + 1 < k then arr[j + 1]!.1.2 else mkApp (mkConst ``List.nil [0]) str
        let ne := mkApp7 (mkConst ``String.Internal.ne_of_code) litᵢ litⱼ nᵢ nⱼ hs[i]! hs[j]! falseRefl
        fa := mkApp6 (mkConst ``Tamarin.forall_ne_cons) str litᵢ litⱼ tailⱼ ne fa
      nodup := mkApp5 (mkConst ``Tamarin.nodup_cons_of_forall_ne) str litᵢ tailᵢ fa nodup
    mkLambdaFVars hs nodup
  g.assign (mkAppN body (codes.map (·.2)).toArray)

/-- `s₁ ≠ s₂` or `¬ s₁ = s₂` for two distinct string literals (D224), by
    `String.Internal.ofList_ne_ofList` (the proof of `simp`'s `String.reduceNe`). -/
elab "tamarin_string_ne" : tactic => liftMetaFinishingTactic fun g => do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let p? : Option Expr := match_expr ty with
    | Not p => some p
    | _ => if ty.isArrow && ty.bindingBody!.isConstOf ``False then some ty.bindingDomain! else none
  let some (_, lhs, rhs) := p?.bind (·.consumeMData.eq?)
    | throwError "tamarin_string_ne: the goal is not `s₁ ≠ s₂`"
  let (.lit (.strVal s₁), .lit (.strVal s₂)) := (lhs.consumeMData, rhs.consumeMData)
    | throwError "tamarin_string_ne: not two string literals"
  if s₁ == s₂ then throwError "tamarin_string_ne: the strings are equal"
  g.assign (← mkStringLitNeProof s₁ s₂)

end Tamarin
