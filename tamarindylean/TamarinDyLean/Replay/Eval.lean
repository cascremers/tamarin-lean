/-
  Deciding a formula on a concrete trace, with a proof (design document §11, item 10).

  `ev` evaluates a formula of the model (`Tamarin.Semantics.Formula.dsl`) on a finite list of
  actions `acts` (the actions of a concrete trace). It answers `some true`, `some false`,
  or `none` when it cannot decide, and `ev_sound` proves that a decisive answer is the
  truth, if `actAt n a ↔ (n, a) ∈ acts`.

  Quantifiers range over `Bytes` and `Nat`; `ev` decides them through their guards, as
  Tamarin's guarded formulas allow. A block of quantifiers `∀ x … . (A ∧ …) → ψ` (or
  `∃ x … . A ∧ …`) has a conjunct `A` that pins `x` to finitely many candidates:
  * an action atom in which `x` occurs below free function symbols only (symbols that
    `app` never rewrites; with natural numbers not `%1` and `%+`, which are numbers):
    `x` is then a part of an argument of some action of `acts`;
  * a constructor in a multiset or a normal remainder after removing the
    other summand, for signatures supporting exact multiset inversion;
  * an equation `x = t`, where `t` mentions neither `x` nor the block's variables;
  * an equation `x = t` where `t` occurs as an argument of a user action guard,
    even if `t` depends on later bound variables;
  * for a timepoint, an action atom at it (an index of `acts`) or an equation `#i = #j`.
  Outside the candidates, the pinning conjunct fails in every extension of the
  environment, so the block holds (`∀`) or fails (`∃`) there.

  The candidates from an action atom come only from the actions that fit it (`fits`): the
  same kind and name, the known arguments' values (those that mention neither the variable
  nor the block's other variables) and the known timepoint. Candidates are taken once
  (`dedup`), and `∧`, `∨`, `→` and the quantifiers stop at the first decisive answer. This
  keeps large blocks (twenty variables on a trace of forty steps) to a few seconds.

  When no guard pins a variable under a multiset union, the elements of a
  matching action argument are candidate values for an existential witness
  or universal counterexample. Only a checked instance gives an answer.

  When no guard pins the variable in an existential difference x + z = y,
  evalGap tries the remaining multiset and checks the equality. A negative
  answer requires a length contradiction. Other failures remain undecided.

  On a numeric right operand, `s << t` holds exactly when `s` is a smaller
  number. Other atoms have no strict subterms. For applications a nonempty
  path through arguments suffices. A miss is conclusive only when the search
  covers every path and neither a natural nor a proper subsum is possible.

  The replay uses `ev` with `native_decide` to prove a lemma on its replayed trace, or its
  negation (`ev_true`, `ev_false`).
-/
import TamarinDyLean.Semantics.NatSubterm
import TamarinDyLean.Correspondence.ModelLemmas
import TamarinDyLean.Traces.Events
import TamarinDyLean.DSL.DataLink
import TamarinDyLean.Equations.Normalise
import TamarinDyLean.Replay.Multiset

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

/-! ## Free symbols and positions -/

section Positions

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable (sig : Signature)

open Tamarin.Semantics.Term in
/-- Induction on terms (a nested inductive type). -/
theorem _root_.Tamarin.Semantics.Term.evInd {P : TheoryTerm → Prop} (hvar : ∀ x, P (.var x)) (hconst : ∀ s, P (.pub s))
    (happ : ∀ f args, (∀ a ∈ args, P a) → P (.app f args)) : ∀ t, P t
  | .var x => hvar x
  | .pub s => hconst s
  | .app f args => happ f args (fun a _ => Tamarin.Semantics.Term.evInd hvar hconst happ a)

open Tamarin.Semantics.Term in
theorem _root_.Tamarin.Semantics.Term.ev_congr' (ρ ρ' : Var → Bytes) :
    ∀ t : TheoryTerm, (∀ x ∈ t.vars, ρ x = ρ' x) → t.ev sig ρ = t.ev sig ρ' := by
  intro t
  induction t using Term.evInd with
  | hvar x => intro h; simp [Term.ev, h x (by simp [Term.vars_var])]
  | hconst s => intro _; simp [Term.ev]
  | happ f args ih =>
    intro h
    simp only [Term.ev, Term.evs_map]
    congr 1
    exact List.map_congr_left fun a ha => ih a ha fun x hx =>
      h x (by simp only [Term.vars_app, List.mem_flatMap]; exact ⟨a, ha, hx⟩)

/-- `app` builds `f(…)` as a node: no equation has `f` at its root, and `f` is neither the
    multiset union, nor a Diffie-Hellman symbol, nor exclusive or, nor a symbol of bilinear
    pairing, nor a user-defined AC symbol. -/
def freeSym (f : String) : Bool :=
  !(sig.multiset && f == "union") && !(sig.dh && Signature.dhSyms.contains f) &&
    !(sig.xor && f == "xor") && !(sig.dh && sig.bp && Signature.bpSyms.contains f) &&
    (sig.rules.all fun r => match r.lhs with
      | .app g _ => g != f
      | .var _ => true) &&
    !(sig.ac.any (·.name == f))

theorem app_of_freeSym {f : String} (h : freeSym sig f = true) (args : List Bytes) :
    Tamarin.app sig f args = node f args := by
  simp only [freeSym, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hdh⟩, hxor⟩, hbp⟩, h2⟩, hac⟩ := h
  have hac' : sig.acSym? f = none := by
    simp only [Signature.acSym?, List.find?_eq_none]
    intro s hs
    simpa using List.any_eq_false.1 hac s hs
  have hfs : sig.rules.findSome? (fun r => r.rewrite? f args) = none := by
    apply List.findSome?_eq_none_iff.2
    intro r hr
    have hr' := h2 r hr
    unfold Equation.rewrite?
    split
    · next g ps he =>
      rw [he] at hr'
      simp only [bne_iff_ne, ne_eq] at hr'
      simp [hr']
    · rfl
  unfold Tamarin.app
  have hc : ¬ (sig.multiset && decide (f = "union")) = true := by
    simpa [beq_iff_eq] using h1
  have hx : ¬ (sig.xor && decide (f = "xor")) = true := by
    simpa [beq_iff_eq] using hxor
  simp only [hc, hdh, hx, hbp, hfs, hac']
  rfl

/-- `freeSym`, for an application in a term of a theory's data: with natural numbers, `%1`
    and `%+` are numbers, not nodes (`appN`). -/
def freeSymN (f : String) : Bool :=
  !(sig.nat && (f == BuiltinConstant.natOne.text || f == BuiltinConstant.natPlus.text)) && freeSym sig f

theorem appN_of_freeSymN {f : String} (h : freeSymN sig f = true) (args : List Bytes) :
    appN sig f args = node f args := by
  simp only [freeSymN, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨hn, hf⟩ := h
  rw [← app_of_freeSym sig hf args]
  unfold appN
  split
  · rcases hn with hn | hn <;> simp_all
  · rcases hn with hn | hn <;> simp_all
  · rfl

/-- The value at a path of argument positions. -/
def proj : List Nat → Bytes → Option Bytes
  | [], b => some b
  | k :: p, b => match b.view? AppF with
    | some x => match x.args[k]? with
      | some c => proj p c
      | none => none
    | none => none

open Tamarin.Semantics.Term in
mutual
/-- A path to an occurrence of `x` in `t` that passes through free symbols only. -/
def _root_.Tamarin.Semantics.Term.pathTo (x : Var) : TheoryTerm → Option (List Nat)
  | .var y => if y = x then some [] else none
  | .pub _ => none
  | .app f args => if freeSymN sig f then Tamarin.Semantics.Term.pathToList x 0 args else none
def _root_.Tamarin.Semantics.Term.pathToList (x : Var) : Nat → List TheoryTerm → Option (List Nat)
  | _, [] => none
  | k, a :: as => match Tamarin.Semantics.Term.pathTo x a with
    | some p => some (k :: p)
    | none => Tamarin.Semantics.Term.pathToList x (k + 1) as
end

theorem pathToList_spec (x : Var) : ∀ (args : List TheoryTerm) (k : Nat) (p : List Nat),
    Term.pathToList sig x k args = some p →
      ∃ j q a, p = (k + j) :: q ∧ args[j]? = some a ∧ Term.pathTo sig x a = some q
  | [], _, _, h => by simp [Term.pathToList] at h
  | a :: as, k, p, h => by
    simp only [Term.pathToList] at h
    split at h
    · next q hq =>
      simp only [Option.some.injEq] at h
      exact ⟨0, q, a, by simp [h], rfl, hq⟩
    · obtain ⟨j, q, b, rfl, hb, hq⟩ := pathToList_spec x as (k + 1) p h
      exact ⟨j + 1, q, b, by simp; omega, by simpa using hb, hq⟩

/-- **The value at the path is the variable's value.** -/
theorem proj_pathTo (x : Var) (ρ : Var → Bytes) :
    ∀ (t : TheoryTerm) (p : List Nat), Term.pathTo sig x t = some p → proj p (t.ev sig ρ) = some (ρ x) := by
  intro t
  induction t using Term.evInd with
  | hvar y =>
    intro p h
    simp only [Term.pathTo] at h
    split at h
    · next he => simp only [Option.some.injEq] at h; subst h; subst he; simp [proj, Term.ev]
    · simp at h
  | hconst s => intro p h; simp [Term.pathTo] at h
  | happ f args ih =>
    intro p h
    simp only [Term.pathTo] at h
    split at h
    · next hf =>
      obtain ⟨j, q, a, rfl, ha, hq⟩ := pathToList_spec sig x args 0 p h
      simp only [Term.ev, Term.evs_map, appN_of_freeSymN sig hf, proj, node_view, Nat.zero_add,
        List.getElem?_map, ha, Option.map_some]
      exact ih a (List.mem_of_getElem? ha) q hq
    · simp at h

/-- The first argument (with its position and path) in which `x` occurs below free
    symbols only. -/
def pathIn (x : Var) (args : List TheoryTerm) : Option (Nat × List Nat) :=
  go 0 args
where
  go : Nat → List TheoryTerm → Option (Nat × List Nat)
    | _, [] => none
    | k, a :: as => match Term.pathTo sig x a with
      | some p => some (k, p)
      | none => go (k + 1) as

theorem pathIn_spec (x : Var) (args : List TheoryTerm) {k : Nat} {p : List Nat}
    (h : pathIn sig x args = some (k, p)) : ∃ a, args[k]? = some a ∧ Term.pathTo sig x a = some p := by
  suffices ∀ (n : Nat) (as : List TheoryTerm), pathIn.go sig x n as = some (k, p) →
      ∃ a, as[k - n]? = some a ∧ n ≤ k ∧ Term.pathTo sig x a = some p by
    obtain ⟨a, ha, -, hp⟩ := this 0 args h
    exact ⟨a, by simpa using ha, hp⟩
  intro n as
  induction as generalizing n with
  | nil => simp [pathIn.go]
  | cons a as ih =>
    intro h
    simp only [pathIn.go] at h
    split at h
    · next q hq =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨a, by simp, Nat.le_refl _, hq⟩
    · obtain ⟨b, hb, hle, hq⟩ := ih (n + 1) h
      refine ⟨b, ?_, by omega, hq⟩
      have : k - n = (k - (n + 1)) + 1 := by omega
      rw [this]; simpa using hb

namespace Replay.Multiset

/-- A potential element must agree with the bindings already fixed in the
    block. Test only projections through free symbols. -/
private def matchesKnown (ρ : Var → Bytes) (kn : Var → Bool) (t : TheoryTerm) (b : Bytes) : Bool :=
  t.vars.all fun y => !kn y || match Term.pathTo sig y t with
    | some p => decide (proj p b = some (ρ y))
    | none => true

private theorem matchesKnown_ev {ρ ρ' : Var → Bytes} {kn : Var → Bool}
    (hk : ∀ y, kn y = true → ρ' y = ρ y) (t : TheoryTerm) :
    matchesKnown sig ρ kn t (t.ev sig ρ') = true := by
  apply List.all_eq_true.mpr
  intro y _
  cases hy : kn y
  · simp
  · simp only [Bool.not_true, Bool.false_or]
    split
    · next p hp => exact decide_eq_true (by rw [proj_pathTo sig y ρ' t p hp, hk y hy])
    · rfl


/-- Inside a union, look for a free path starting at a constructor.
    The constructor contributes a single element even for nested sums. -/
private def elementPath (x : Var) : TheoryTerm → Option (TheoryTerm × List Nat)
  | .app f args =>
    if f = "union" then (args.map (elementPath x)).findSome? id
    else if freeSymN sig f then (Term.pathTo sig x (.app f args)).map (.app f args, ·) else none
  | _ => none

private theorem app_union (hm : sig.multiset = true) (args : List Bytes) :
    appN sig "union" args = mkUnion args := by
  cases hn : sig.nat <;> simp [appN, hn, Tamarin.app, hm, BuiltinConstant.natOne, BuiltinConstant.natPlus]

private theorem elementPath_sound (hm : sig.multiset = true) (x : Var) (ρ : Var → Bytes)
    (t : TheoryTerm) {a : TheoryTerm} {p : List Nat} (hp : elementPath sig x t = some (a,p)) :
    ∃ v ∈ unionArgs (t.ev sig ρ), unionArgs v = [v] ∧ v = a.ev sig ρ ∧ proj p v = some (ρ x) := by
  induction t using Term.evInd with
  | hvar | hconst => simp [elementPath] at hp
  | happ f args ih =>
    simp only [elementPath] at hp
    split at hp
    · next hf =>
      subst f
      obtain ⟨_, hmem, rfl⟩ := List.exists_of_findSome?_eq_some hp
      obtain ⟨a, ha, h⟩ := List.mem_map.mp hmem
      obtain ⟨v, hv, hflat, hproj⟩ := ih a ha h
      refine ⟨v, ?_, hflat, hproj⟩
      rw [Term.ev, Term.evs_map, app_union sig hm]
      exact element (List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, hv⟩) hflat
    · next hf =>
      split at hp
      · next hfree =>
        obtain ⟨q, hp', heq⟩ := Option.map_eq_some_iff.mp hp
        cases heq
        have he := proj_pathTo sig x ρ (.app f args) p hp'
        rw [Term.ev, appN_of_freeSymN sig hfree] at he ⊢
        rw [unionArgs_node hf]
        exact ⟨_, List.mem_singleton_self _, unionArgs_node hf, rfl, he⟩
      · cases hp

private abbrev Projection [Bytes.Def] := Bytes → List Bytes

/-- Expose the summands independently of how the binary unions were grouped. -/
private def summands : TheoryTerm → List TheoryTerm
  | .app f [a,b] => if f = "union" then summands a ++ summands b else [.app f [a,b]]
  | t => [t]

private def parts (ρ : Var → Bytes) (a : TheoryTerm) := unionArgs (a.ev sig ρ)

private theorem summands_sound (hm : sig.multiset = true) (ρ : Var → Bytes)
    (t : TheoryTerm) (h : ∀ a ∈ summands t, parts sig ρ a ≠ []) :
    parts sig ρ t ≠ [] ∧ (parts sig ρ t).Perm ((summands t).flatMap (parts sig ρ)) := by
  fun_induction summands t with
  | case1 a b iha ihb =>
    obtain ⟨ha,pa⟩ := iha fun u hu => h u (List.mem_append_left _ hu)
    obtain ⟨hb,pb⟩ := ihb fun u hu => h u (List.mem_append_right _ hu)
    have hp := pair_parts ha hb
    unfold parts
    rw [Term.ev, Term.evs_map, app_union sig hm, List.flatMap_append]
    simp only [List.map_cons, List.map_nil]
    refine ⟨fun he => ?_, hp.trans (pa.append pb)⟩
    rw [he] at hp
    exact ha (List.append_eq_nil_iff.mp (List.nil_perm.mp hp)).1
  | case2 | case3 => simpa using h

/-- Factor out the target variable and all known summands. An additional
    free constructor contributes exactly one unknown element. -/
private def rest (ρ : Var → Bytes) (kn : Var → Bool) (x : Var) (t : TheoryTerm) :
    Option Projection :=
  let ts := summands t
  if .var x ∈ ts then
    let others := ts.erase (.var x)
    let known := others.filter fun a => a.vars.all kn
    let unknown := others.filter fun a => !(a.vars.all kn)
    if known.all (fun a => !(parts sig ρ a).isEmpty) then
      let ys := known.flatMap (parts sig ρ)
      match unknown with
      | [] => some fun v =>
        let vs := unionArgs v
        if ys.length < vs.length then [assemble (ys.foldl List.erase vs)] else []
      | [.app f args] =>
        if freeSymN sig f && f != "union" then some fun v =>
          let vs := ys.foldl List.erase (unionArgs v)
          if 1 < vs.length then
            (vs.filter (matchesKnown sig ρ kn (.app f args))).map fun y => assemble (vs.erase y)
          else []
        else none
      | _ => none
    else none
  else none

private theorem rest_sound (hd : BytesDisjoint) (hs : canInvert sig) (hm : sig.multiset = true)
    (x : Var) {ρ ρ' : Var → Bytes} (hn : IsNormal sig (ρ' x)) {kn : Var → Bool}
    (hk : ∀ y, kn y = true → ρ' y = ρ y) {t : TheoryTerm} {p : Projection}
    (hp : rest sig ρ kn x t = some p) : ρ' x ∈ p (t.ev sig ρ') := by
  let k := fun a : TheoryTerm => a.vars.all kn
  let others := (summands t).erase (.var x)
  let known := others.filter k
  let unknown := others.filter fun a => !k a
  let ys := known.flatMap (parts sig ρ)
  unfold rest at hp
  dsimp only at hp
  split at hp
  · next hx =>
    split at hp
    · next hgood =>
      have same : ∀ a ∈ known, parts sig ρ' a = parts sig ρ a := by
        intro a ha
        unfold parts
        rw [Term.ev_congr' sig ρ' ρ a (fun y hy => hk y (List.all_eq_true.mp (List.mem_filter.mp ha).2 y hy))]
      have perm : (summands t).Perm (known ++ unknown ++ [.var x]) :=
        (List.perm_cons_erase hx).trans (List.perm_append_comm (l₁ := ([.var x] : List TheoryTerm)) (l₂ := others) |>.trans
          ((List.filter_append_perm k others).symm.append_right _))
      have recover (hu : ∀ a ∈ unknown, parts sig ρ' a ≠ []) :
          (unionArgs (t.ev sig ρ')).Perm (ys ++
            (unknown.flatMap (parts sig ρ') ++ unionArgs (ρ' x))) := by
        have nonempty : ∀ a ∈ summands t, parts sig ρ' a ≠ [] := by
          intro a ha
          have h := perm.subset ha
          simp only [List.mem_append, List.mem_singleton] at h
          rcases h with (ha|ha)|rfl
          · rw [same a ha]
            simpa using List.all_eq_true.mp hgood a ha
          · exact hu _ ha
          · exact normal_parts hd hs hn
        have h := (summands_sound sig hm ρ' t nonempty).2.trans (perm.flatMap_right (parts sig ρ'))
        have heq : known.flatMap (parts sig ρ') = ys := by
          simp only [ys, List.flatMap_def, List.map_congr_left same]
        rw [List.flatMap_append, List.flatMap_append, heq, List.append_assoc] at h
        simpa [parts, Term.ev] using h
      split at hp
      · next he =>
        change unknown = [] at he
        cases hp
        have h := recover (by simp [he])
        rw [he, List.flatMap_nil, List.nil_append] at h
        obtain ⟨hl,hr⟩ := remainder hd hs hn h
        dsimp only
        rw [ite_eq_left hl]
        exact List.mem_singleton.mpr hr.symm
      · next f args he =>
        change unknown = [.app f args] at he
        split at hp
        · next hf =>
          cases hp
          simp only [Bool.and_eq_true, bne_iff_ne] at hf
          have helem : parts sig ρ' (.app f args) = [(.app f args : TheoryTerm).ev sig ρ'] := by
            unfold parts
            rw [Term.ev, appN_of_freeSymN sig hf.1, unionArgs_node hf.2]
          have h := recover (by simp [he, helem])
          rw [he, List.flatMap_cons, List.flatMap_nil, helem, List.append_nil] at h
          have rem := erase_perm h
          obtain ⟨hl,hr⟩ := remainder hd hs hn rem
          simp only [List.length_singleton, List.foldl_cons, List.foldl_nil] at hl hr
          dsimp only
          rw [ite_eq_left hl]
          exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨rem.symm.subset (by simp), matchesKnown_ev sig hk _⟩, hr⟩
        · cases hp
      · cases hp
    · cases hp
  · cases hp

/-- Select the first argument with a projection, keeping its position. -/
private def selectArg : List (Option Projection) → Option (List Bytes → List Bytes)
  | [] => none
  | some p :: _ => some fun vs => vs.head?.toList.flatMap p
  | none :: ps => (selectArg ps).map fun p vs => p vs.tail

private theorem selectArg_sound {F : TheoryTerm → Option Projection}
    {ρ : Var → Bytes} {v : Bytes} {args : List TheoryTerm}
    (ih : ∀ a ∈ args, ∀ p, F a = some p → v ∈ p (a.ev sig ρ))
    {p : List Bytes → List Bytes} (h : selectArg (args.map F) = some p) :
    v ∈ p (args.map (Term.ev sig ρ)) := by
  induction args generalizing p with
  | nil => simp [selectArg] at h
  | cons a args hi =>
    rw [List.map_cons] at h
    cases he : F a with
    | some q =>
      rw [he, selectArg] at h; cases h
      simpa using ih a (by simp) q he
    | none =>
      rw [he, selectArg] at h
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hi (fun b hb => ih b (by simp [hb])) hq

/-- Compile a projection from a guard term. Free symbols preserve argument
    positions. At a union use an element path or a normal remainder. -/
def project (ρ : Var → Bytes) (kn : Var → Bool) (x : Var) : TheoryTerm → Option Projection
  | .app f args =>
    if f = "union" then
      match elementPath sig x (.app f args) with
      | some (a,p) => some fun b => ((unionArgs b).filter (matchesKnown sig ρ kn a)).filterMap (proj p)
      | none => rest sig ρ kn x (.app f args)
    else if freeSymN sig f then
      (selectArg (args.map (project ρ kn x))).map fun p b =>
        match b.view? AppF with
        | some v => p v.args
        | none => []
    else none
  | _ => none

theorem project_sound (hd : BytesDisjoint) (hs : canInvert sig) (x : Var) {ρ ρ' : Var → Bytes}
    (hn : IsNormal sig (ρ' x)) {kn : Var → Bool} (hk : ∀ y, kn y = true → ρ' y = ρ y)
    (t : TheoryTerm) (p : Projection) (hp : project sig ρ kn x t = some p) :
    ρ' x ∈ p (t.ev sig ρ') := by
  have hm : sig.multiset = true := by
    simp only [canInvert, Bool.and_eq_true, and_assoc] at hs
    exact hs.1
  induction t using Term.evInd generalizing p with
  | hvar | hconst => simp [project] at hp
  | happ f args ih =>
    unfold project at hp
    split at hp
    · next hf =>
      subst f
      split at hp
      · next a q hq =>
        cases hp
        obtain ⟨v, hv, -, rfl, hv'⟩ := elementPath_sound sig hm x ρ' _ hq
        exact List.mem_filterMap.mpr ⟨_, List.mem_filter.mpr ⟨hv, matchesKnown_ev sig hk _⟩, hv'⟩
      · exact rest_sound sig hd hs hm x hn hk hp
    · split at hp
      · next hfree =>
        obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
        simp only [Term.ev, Term.evs_map, appN_of_freeSymN sig hfree, node_view]
        exact selectArg_sound sig ih hq
      · cases hp

end Replay.Multiset

end Positions

/-! ## The evaluator -/

section Eval

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable (sig : Signature) (acts : List (Nat × LAction DFact))

/-- The action that an atom `fa @ i` reads (as `Formula.dsl` does). -/
def actVal (ρ : Var → Bytes) (fa : Fact TheoryTerm) : LAction DFact :=
  if fa.name = "K" then .K ((fa.args.headD (.pub "")).ev sig ρ)
  else .user { name := fa.name, persistent := fa.persistent, args := fa.args.map (Term.ev sig ρ) }

/-- A value fits a term if the term mentions an unknown variable (`kn` is false on it), or
    if the value is the term's value. -/
def termFits (ρ : Var → Bytes) (kn : Var → Bool) (t : TheoryTerm) (b : Bytes) : Bool :=
  !(t.vars.all kn) || decide (b = t.ev sig ρ)

/-- Argument-wise `termFits`, with equal lengths. -/
def argsFit (ρ : Var → Bytes) (kn : Var → Bool) : List TheoryTerm → List Bytes → Bool
  | [], [] => true
  | t :: ts, b :: bs => termFits sig ρ kn t b && argsFit ρ kn ts bs
  | _, _ => false

/-- An action fits an atom: same kind and name, and the arguments fit. -/
def actFits (ρ : Var → Bytes) (kn : Var → Bool) (fa : Fact TheoryTerm) : LAction DFact → Bool
  | .K m => fa.name == "K" && termFits sig ρ kn (fa.args.headD (.pub "")) m
  | .user f => fa.name != "K" && f.name == fa.name && f.persistent == fa.persistent &&
      argsFit sig ρ kn fa.args f.args

/-- An action of the trace fits the atom `fa @ j`: it fits as an action, and it is at
    `j`'s index if `j` is known (`kt`). An action that the atom reads in an environment
    that agrees with `ρ`, `τ` on the known variables fits (`fits_actVal`). -/
def fits (ρ : Var → Bytes) (τ : TimepointVar → Nat) (kn : Var → Bool) (kt : TimepointVar → Bool)
    (fa : Fact TheoryTerm) (j : TimepointVar) (e : Nat × LAction DFact) : Bool :=
  (!(kt j) || decide (e.1 = τ j)) && actFits sig ρ kn fa e.2

/-- The actions that fit the atom `fa @ j`. -/
def fitting (ρ : Var → Bytes) (τ : TimepointVar → Nat) (kn : Var → Bool) (kt : TimepointVar → Bool)
    (fa : Fact TheoryTerm) (j : TimepointVar) : List (Nat × LAction DFact) :=
  acts.filter (fits sig ρ τ kn kt fa j)

/-- The known message variables when `x` is quantified in a block with `inner`. -/
def knMsg (inner : List QVar) (x : Var) (z : Var) : Bool :=
  z != x && !inner.contains (.msg z)

/-- The known message variables when a timepoint is quantified in a block with `inner`. -/
def knMsg' (inner : List QVar) (z : Var) : Bool :=
  !inner.contains (.msg z)

/-- The known timepoints when `i` is quantified in a block with `inner`. -/
def knTime (inner : List QVar) (i : TimepointVar) (j : TimepointVar) : Bool :=
  j != i && !inner.contains (.time j)

/-- The known timepoints when a message variable is quantified in a block with `inner`. -/
def knTime' (inner : List QVar) (j : TimepointVar) : Bool :=
  !inner.contains (.time j)

/-- The candidates for a variable at position `k` and path `p` of an atom named `name`:
    the parts at that path of the actions' arguments. -/
def actCands (name : String) (k : Nat) (p : List Nat) : List Bytes :=
  acts.filterMap fun e => match e.2 with
    | .K m => if name = "K" ∧ k = 0 then proj p m else none
    | .user f => if name ≠ "K" ∧ f.name = name then
        (match f.args[k]? with | some c => proj p c | none => none) else none

/-- Candidates for `x` from an equation `s = t`: `x` occurs in `s` below free symbols, and
    `t` mentions neither `x` nor the block's variables `inner`. The candidate is the part of
    `t`'s value at `x`'s position in `s` (e.g. `x = t`, or `h(x) = h('a')`). -/
def eqPin (ρ : Var → Bytes) (inner : List QVar) (x : Var) (s t : TheoryTerm) : Option (List Bytes) :=
  if (!(t.vars.contains x) && t.vars.all (fun z => !inner.contains (.msg z))) = true then
    (Term.pathTo sig x s).map fun p => match proj p (t.ev sig ρ) with
      | some v => [v]
      | none => []
  else none

/-- Candidates for the message variable `x` from the conjunct `c` of a block that binds
    `inner`: an action atom (the parts of the fitting actions), or an equation `x = t`. -/
def msgPin (ρ : Var → Bytes) (τ : TimepointVar → Nat) (inner : List QVar) (x : Var) :
    Formula → Option (List Bytes)
  | .action fa j =>
    if fa.name = "K" then
      (match fa.args with
       | a :: _ => (Term.pathTo sig x a).map fun p =>
           actCands (fitting sig acts ρ τ (knMsg inner x) (knTime' inner) fa j) "K" 0 p
       | [] => none)
    else (pathIn sig x fa.args).map fun (k, p) =>
      actCands (fitting sig acts ρ τ (knMsg inner x) (knTime' inner) fa j) fa.name k p
  | .eq s t => (eqPin sig ρ inner x s t).orElse fun _ => eqPin sig ρ inner x t s
  | _ => none

/-- A guard x = t, A(...,t,...) pins x even when t mentions variables
    quantified later in the same block. Look only at actual user actions. -/
def aliasAction (t : TheoryTerm) : Formula → Option (List Bytes)
  | .action fa _ =>
    if fa.name ≠ "K" ∧ t ∈ fa.args then
      some (actCands acts fa.name (fa.args.idxOf t) [])
    else none
  | _ => none

def aliasPin (guards : List Formula) (x : Var) : Formula → Option (List Bytes)
  | .eq s t =>
    if s = .var x then guards.findSome? (aliasAction acts t)
    else if t = .var x then guards.findSome? (aliasAction acts s)
    else none
  | _ => none

def basicPin (ρ : Var → Bytes) (τ : TimepointVar → Nat) (inner : List QVar)
    (x : Var) (guards : List Formula) : Option (List Bytes) :=
  (guards.findSome? (msgPin sig acts ρ τ inner x)).orElse fun _ =>
    guards.findSome? (aliasPin acts guards x)

/-- Only use an exhaustive multiset projection for a variable ranging over
    normal forms. Ordinary pins have priority, including aliases. -/
private def multisetPin (ρ : Var → Bytes) (τ : TimepointVar → Nat) (inner : List QVar)
    (x : Var) : Formula → Option (List Bytes)
  | .action fa j =>
    if fa.name = "K" then none else
      (Replay.Multiset.selectArg (fa.args.map (Replay.Multiset.project sig ρ (knMsg inner x) x))).map
        fun p => (fitting sig acts ρ τ (knMsg inner x) (knTime' inner) fa j).flatMap fun e =>
          match e.2 with
          | .user f => p f.args
          | _ => []
  | .eq s t =>
    let pin (a b : TheoryTerm) := if b.vars.all (knMsg inner x) then
      (Replay.Multiset.project sig ρ (knMsg inner x) x a).map fun p => p (b.ev sig ρ)
      else none
    (pin s t).orElse fun _ => pin t s
  | _ => none

def blockPin (ρ : Var → Bytes) (τ : TimepointVar → Nat) (inner : List QVar)
    (x : Var) (guards : List Formula) (nf : Bool) : Option (List Bytes) :=
  (basicPin sig acts ρ τ inner x guards).orElse fun _ =>
    if nf && Replay.Multiset.canInvert sig then
      guards.findSome? (multisetPin sig acts ρ τ inner x)
    else none

/-- A variable in an action argument `x + y` may itself stand for a union.
    Try the individual elements as witnesses or counterexamples only. The
    search need not cover every split and never infers absence from failure. -/
def unionCands (ρ : Var → Bytes) (τ : TimepointVar → Nat) (inner : List QVar)
    (x : Var) (guards : List Formula) : List Bytes :=
  if !sig.multiset then [] else
  guards.flatMap fun
    | .action fa j =>
      fa.args.zipIdx.flatMap fun
        | (.app "union" args, k) =>
          if .var x ∈ args then
            let fs := fitting sig acts ρ τ (knMsg inner x) (knTime' inner) fa j
            (actCands fs fa.name k []).flatMap unionArgs
          else []
        | _ => []
    | _ => []

/-- Candidates for the timepoint `i`: an action atom at `i` (the indices of the fitting
    actions), or `#i = #j` with `j` free of `inner`. -/
def timePin (ρ : Var → Bytes) (τ : TimepointVar → Nat) (inner : List QVar) (i : TimepointVar) :
    Formula → Option (List Nat)
  | .action fa j =>
    if j = i then some ((fitting sig acts ρ τ (knMsg' inner) (knTime inner i) fa j).map (·.1))
    else none
  | .teq a b =>
    if a = i ∧ b ≠ i ∧ ¬ inner.contains (.time b) then some [τ b]
    else if b = i ∧ a ≠ i ∧ ¬ inner.contains (.time a) then some [τ a] else none
  | _ => none

/-- A block of universal quantifiers, and its body. -/
def stripAll : Formula → List QVar × Formula
  | .all v g => (v :: (stripAll g).1, (stripAll g).2)
  | g => ([], g)

/-- A block of existential quantifiers, and its body. -/
def stripEx : Formula → List QVar × Formula
  | .ex v g => (v :: (stripEx g).1, (stripEx g).2)
  | g => ([], g)

/-- The conjuncts of a formula. -/
def conjuncts : Formula → List Formula
  | .and g h => conjuncts g ++ conjuncts h
  | g => [g]

/-- The guards of a universal block: the conjuncts of the antecedent of its body. -/
def allGuards (g : Formula) : List Formula :=
  match (stripAll g).2 with
  | .imp a _ => conjuncts a
  | _ => []

/-- The guards of an existential block: the conjuncts of its body. -/
def exGuards (g : Formula) : List Formula := conjuncts (stripEx g).2

/-- The sort test of a quantified message variable. -/
def sortOk : MSort → Bytes → Bool
  | .pub, b => isPubOf sig b
  | .fresh, b => isFresh b
  | .nat, b => isNat b
  | .msg, _ => true

/-- A list without repetitions. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ dedup l then dedup l else a :: dedup l

def and3 : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def or3 : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def imp3 : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some true => some true
  | some true, some false => some false
  | _, _ => none

def iff3 : Option Bool → Option Bool → Option Bool
  | some a, some b => some (a == b)
  | _, _ => none

/-- `and3`, which evaluates its second argument only if the first is not `some false`. -/
def andS (a : Option Bool) (b : Unit → Option Bool) : Option Bool :=
  match a with
  | some false => some false
  | _ => and3 a (b ())

/-- `or3`, which evaluates its second argument only if the first is not `some true`. -/
def orS (a : Option Bool) (b : Unit → Option Bool) : Option Bool :=
  match a with
  | some true => some true
  | _ => or3 a (b ())

/-- `imp3`, which evaluates its second argument only if the first is not `some false`. -/
def impS (a : Option Bool) (b : Unit → Option Bool) : Option Bool :=
  match a with
  | some false => some true
  | _ => imp3 a (b ())

/-- `∀` over a finite list, three-valued; it stops at the first `some false`. -/
def qAll {α : Type} (f : α → Option Bool) : List α → Option Bool
  | [] => some true
  | a :: l => andS (f a) fun _ => qAll f l

/-- `∃` over a finite list, three-valued; it stops at the first `some true`. -/
def qEx {α : Type} (f : α → Option Bool) : List α → Option Bool
  | [] => some false
  | a :: l => orS (f a) fun _ => qEx f l

/-- A Boolean check that a value is a normal form: sound (`normB_sound`), not complete (`n`
    bounds the depth, and a union of more than two elements is not recognised). The evaluator
    uses it for the counterexamples and witnesses of variables that range over normal forms
    (decision D71). -/
def normB : Nat → Bytes → Bool
  | 0, _ => false
  | n + 1, b =>
    isPub b || isFresh b ||
      match b.view? AppF with
      | some v => sig.hasSym v.sym v.args.length && v.args.all (normB n) &&
          decide (Tamarin.app sig v.sym v.args = b)
      | none => false

/-- The depth bound of `normB` in the evaluator. -/
def normFuel : Nat := 64

/-- Fold the remaining elements using binary unions. Check each element separately
    since a normalised union can have more than two children. -/
def gapWitness : List Bytes → Option Bytes
  | [] => none
  | [a] => if normB sig normFuel a then some a else none
  | a :: b :: rest =>
    if normB sig normFuel a && sig.hasSym "union" 2 then
      (gapWitness (b :: rest)).map fun z => Tamarin.app sig "union" [a, z]
    else none

/-- A flattened union can have more arguments than the binary symbol. Rebuild
    it from its elements and compare the resulting normal form. -/
def normalCandidate (b : Bytes) : Bool :=
  normB sig normFuel b || (sig.multiset && decide (gapWitness sig (unionArgs b) = some b))

/-- A candidate's answer for `∀` over normal forms (`nf`, D71): a counterexample must pass
    `normalCandidate`, otherwise the answer is unknown. -/
def guardAll (nf : Bool) (b : Bytes) (r : Option Bool) : Option Bool :=
  if (nf && !normalCandidate sig b) = true then (if r = some false then none else r) else r

/-- A candidate's answer for `∃` over normal forms (`nf`, D71): a witness must pass `normalCandidate`,
    otherwise the answer is unknown. -/
def guardEx (nf : Bool) (b : Bytes) (r : Option Bool) : Option Bool :=
  if (nf && !normalCandidate sig b) = true then (if r = some true then none else r) else r

/-- A last resort when the guard cannot pin a message. Subtraction only *proposes*
    a witness. An unsuccessful attempt is inconclusive unless a length bound rules
    out every possible witness, including values outside the normal forms. -/
def evalGap (ρ : Var → Bytes) (x : Var) (g : Formula) : Option Bool :=
  match g with
  | .eq (.app "union" [s, .var z]) t =>
    if sig.multiset = true ∧ z = x ∧ x ∉ s.vars ∧ x ∉ t.vars then
      let a := s.ev sig ρ
      let b := t.ev sig ρ
      if 2 ≤ (unionArgs a).length ∧ (unionArgs b).length < (unionArgs a).length then some false
      else
        match gapWitness sig ((unionArgs a).foldl List.erase (unionArgs b)) with
        | some v => if sortOk sig x.sort v && decide (Tamarin.app sig "union" [a, v] = b)
                    then some true else none
        | none => none
    else none
  | _ => none

/-- A message can lie below a number only if it is itself a smaller number. -/
def evalNatSubterm (a b : Bytes) : Option Bool :=
  if sig.nat then (natOf? b).map fun n => (natOf? a).any (· < n)
  else none

/-- Look for a nonempty path from `b` to `a` through application arguments.
    Failure is inconclusive, for example for a proper subsum modulo AC. -/
def belowArg (a : Bytes) : Nat → Bytes → Bool
  | 0, _ => false
  | n + 1, b =>
    match b.view? AppF with
    | some v => v.args.any fun c => decide (a = c) || belowArg a n c
    | none => false

/-- Exclude `a` down every argument path. Stay conservative at numbers,
    at depth exhaustion, and at nodes with enough arguments for a proper
    subsum of at least two elements. -/
def excludesArg (a : Bytes) : Nat → Bytes → Bool
  | 0, _ => false
  | n + 1, b =>
    !isNat b && match b.view? AppF with
    | none => true
    | some v => decide (v.args.length ≤ 2) &&
      v.args.all fun c => decide (c ≠ a) && excludesArg a n c

def evalSubterm (a b : Bytes) : Option Bool :=
  match evalNatSubterm sig a b with
  | some v => some v
  | none =>
    if (b.view? AppF).isNone then some false
    else if belowArg a normFuel b then some true
    else if excludesArg a normFuel b then some false else none

/-- **The evaluator.** -/
def ev : (Var → Bytes) → (TimepointVar → Nat) → Formula → Option Bool
  | ρ, τ, .action fa i => some (decide ((τ i, actVal sig ρ fa) ∈ acts))
  | _, τ, .tless i j => some (decide (τ i < τ j))
  | _, τ, .teq i j => some (decide (τ i = τ j))
  | ρ, _, .eq s t => some (decide (s.ev sig ρ = t.ev sig ρ))
  | ρ, _, .subterm s t => evalSubterm sig (s.ev sig ρ) (t.ev sig ρ)
  | _, _, .true => some true
  | _, _, .false => some false
  | ρ, τ, .not g => (ev ρ τ g).map (!·)
  | ρ, τ, .and g h => andS (ev ρ τ g) fun _ => ev ρ τ h
  | ρ, τ, .or g h => orS (ev ρ τ g) fun _ => ev ρ τ h
  | ρ, τ, .imp g h => impS (ev ρ τ g) fun _ => ev ρ τ h
  | ρ, τ, .iff g h => iff3 (ev ρ τ g) (ev ρ τ h)
  | ρ, τ, .all (.msg x) g =>
    if (stripAll g).1.contains (.msg x) then none else
    match blockPin sig acts ρ τ (stripAll g).1 x (allGuards g) (decide (x ∈ g.nfVars sig)) with
    | some C => qAll (fun b => guardAll sig (decide (x ∈ g.nfVars sig)) b (ev (updEnv ρ x b) τ g))
        (dedup (C.filter (sortOk sig x.sort)))
    | none =>
      let C := unionCands sig acts ρ τ (stripAll g).1 x (allGuards g)
      if qAll (fun b => guardAll sig (decide (x ∈ g.nfVars sig)) b (ev (updEnv ρ x b) τ g))
          (dedup (C.filter (sortOk sig x.sort))) = some false then some false else none
  | ρ, τ, .all (.time i) g =>
    if (stripAll g).1.contains (.time i) then none else
    match (allGuards g).findSome? (timePin sig acts ρ τ (stripAll g).1 i) with
    | some C => qAll (fun n => ev ρ (updTime τ i n) g) (dedup C)
    | none => none
  | ρ, τ, .ex (.msg x) g =>
    if (stripEx g).1.contains (.msg x) then none else
    match blockPin sig acts ρ τ (stripEx g).1 x (exGuards g) (decide (x ∈ g.nfVars sig)) with
    | some C => qEx (fun b => guardEx sig (decide (x ∈ g.nfVars sig)) b (ev (updEnv ρ x b) τ g))
        (dedup (C.filter (sortOk sig x.sort)))
    | none =>
      let C := unionCands sig acts ρ τ (stripEx g).1 x (exGuards g)
      if qEx (fun b => guardEx sig (decide (x ∈ g.nfVars sig)) b (ev (updEnv ρ x b) τ g))
          (dedup (C.filter (sortOk sig x.sort))) = some true then some true else evalGap sig ρ x g
  | ρ, τ, .ex (.time i) g =>
    if (stripEx g).1.contains (.time i) then none else
    match (exGuards g).findSome? (timePin sig acts ρ τ (stripEx g).1 i) with
    | some C => qEx (fun n => ev ρ (updTime τ i n) g) (dedup C)
    | none => none

end Eval

/-! ## Soundness -/

section Sound

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature} {acts : List (Nat × LAction DFact)} {actAt : Nat → LAction DFact → Prop}

/-- Environments that agree outside the variables `vs`. -/
def Agree (vs : List QVar) (ρ : Var → Bytes) (τ : TimepointVar → Nat) (ρ' : Var → Bytes)
    (τ' : TimepointVar → Nat) : Prop :=
  (∀ y, QVar.msg y ∉ vs → ρ' y = ρ y) ∧ (∀ j, QVar.time j ∉ vs → τ' j = τ j)

/-- The domain of a quantified message variable: its sort, and normal forms if it occurs below
    the multiset union or a Diffie-Hellman symbol (D71). -/
def InDom (sig : Signature) (x : Var) (g : Formula) (b : Bytes) : Prop :=
  sortOk sig x.sort b = true ∧ (x ∈ g.nfVars sig → IsNormal sig b)

theorem dsl_all_msg {x : Var} {g : Formula} {ρ : Var → Bytes} {τ : TimepointVar → Nat} :
    (Formula.all (.msg x) g).dsl sig actAt ρ τ ↔
      ∀ b, InDom sig x g b → g.dsl sig actAt (updEnv ρ x b) τ := by
  cases hs : x.sort with
  | pub =>
    simp only [Formula.dsl, hs, InDom, sortOk]
    exact ⟨fun h b hb => h b hb.1, fun h b hb => h b ⟨hb, fun _ => .pub b (isPub_of_isPubOf hb)⟩⟩
  | fresh =>
    simp only [Formula.dsl, hs, InDom, sortOk]
    exact ⟨fun h b hb => h b hb.1, fun h b hb => h b ⟨hb, fun _ => .fresh b hb⟩⟩
  | nat =>
    simp only [Formula.dsl, hs, InDom, sortOk]
    exact ⟨fun h b hb => h b hb.1, fun h b hb => h b ⟨hb, fun _ => isNormal_of_isNat sig hb⟩⟩
  | msg => by_cases hn : x ∈ g.nfVars sig <;> simp [Formula.dsl, hs, InDom, sortOk, hn]

theorem dsl_ex_msg {x : Var} {g : Formula} {ρ : Var → Bytes} {τ : TimepointVar → Nat} :
    (Formula.ex (.msg x) g).dsl sig actAt ρ τ ↔
      ∃ b, InDom sig x g b ∧ g.dsl sig actAt (updEnv ρ x b) τ := by
  cases hs : x.sort with
  | pub =>
    simp only [Formula.dsl, hs, InDom, sortOk]
    exact ⟨fun ⟨b, hb, h⟩ => ⟨b, ⟨hb, fun _ => .pub b (isPub_of_isPubOf hb)⟩, h⟩, fun ⟨b, hb, h⟩ => ⟨b, hb.1, h⟩⟩
  | fresh =>
    simp only [Formula.dsl, hs, InDom, sortOk]
    exact ⟨fun ⟨b, hb, h⟩ => ⟨b, ⟨hb, fun _ => .fresh b hb⟩, h⟩, fun ⟨b, hb, h⟩ => ⟨b, hb.1, h⟩⟩
  | nat =>
    simp only [Formula.dsl, hs, InDom, sortOk]
    exact ⟨fun ⟨b, hb, h⟩ => ⟨b, ⟨hb, fun _ => isNormal_of_isNat sig hb⟩, h⟩,
      fun ⟨b, hb, h⟩ => ⟨b, hb.1, h⟩⟩
  | msg => by_cases hn : x ∈ g.nfVars sig <;> simp [Formula.dsl, hs, InDom, sortOk, hn]

theorem normB_sound : ∀ (n : Nat) (b : Bytes), normB sig n b = true → IsNormal sig b
  | 0, b, h => by simp [normB] at h
  | n + 1, b, h => by
    simp only [normB, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact .pub b h
    · exact .fresh b h
    · split at h
      · next v hv =>
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hs, ha⟩, he⟩ := h
        rw [← he]
        exact .app v.sym v.args hs (fun a hm => normB_sound n a (ha a hm))
      · cases h

private theorem gapWitness_normal : ∀ (xs : List Bytes) (v : Bytes),
    gapWitness sig xs = some v → IsNormal sig v
  | [], _, h => by cases h
  | [a], v, h => by
    simp only [gapWitness] at h
    split at h
    · cases h; exact normB_sound _ _ (by assumption)
    · cases h
  | a :: b :: rest, v, h => by
    simp only [gapWitness] at h
    split at h
    · next ok =>
      rw [Bool.and_eq_true] at ok
      obtain ⟨ha, hs⟩ := ok
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      refine .app "union" [a, z] hs ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact normB_sound _ _ ha
      · exact gapWitness_normal _ _ hz
    · cases h

private theorem normalCandidate_sound {b : Bytes} (h : normalCandidate sig b = true) :
    IsNormal sig b := by
  simp only [normalCandidate, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.elim (normB_sound _ _) fun h => gapWitness_normal _ _ h.2

theorem guardAll_some {nf : Bool} {b : Bytes} {r : Option Bool} {c : Bool}
    (h : guardAll sig nf b r = some c) : r = some c := by
  unfold guardAll at h
  split at h
  · split at h
    · cases h
    · exact h
  · exact h

theorem guardEx_some {nf : Bool} {b : Bytes} {r : Option Bool} {c : Bool}
    (h : guardEx sig nf b r = some c) : r = some c := by
  unfold guardEx at h
  split at h
  · split at h
    · cases h
    · exact h
  · exact h

theorem guardAll_false {nf : Bool} {b : Bytes} {r : Option Bool}
    (h : guardAll sig nf b r = some false) (hnf : nf = true) : IsNormal sig b := by
  by_cases hb : normalCandidate sig b = true
  · exact normalCandidate_sound hb
  · have hc : (nf && !normalCandidate sig b) = true := by simp [hnf, hb]
    unfold guardAll at h
    rw [ite_eq_left hc] at h
    split at h
    · cases h
    · next hr => exact absurd h hr

theorem guardEx_true {nf : Bool} {b : Bytes} {r : Option Bool}
    (h : guardEx sig nf b r = some true) (hnf : nf = true) : IsNormal sig b := by
  by_cases hb : normalCandidate sig b = true
  · exact normalCandidate_sound hb
  · have hc : (nf && !normalCandidate sig b) = true := by simp [hnf, hb]
    unfold guardEx at h
    rw [ite_eq_left hc] at h
    split at h
    · cases h
    · next hr => exact absurd h hr

theorem updEnv_ne {ρ : Var → Bytes} {x y : Var} {b : Bytes} (h : y ≠ x) : updEnv ρ x b y = ρ y := by
  simp [updEnv, h]

theorem updTime_ne {τ : TimepointVar → Nat} {i j : TimepointVar} {n : Nat} (h : j ≠ i) : updTime τ i n j = τ j := by
  simp [updTime, h]

/-- A universal block holds if its body holds in every environment that only changes
    the block's variables. -/
theorem dsl_of_stripAll (g : Formula) : ∀ (ρ : Var → Bytes) (τ : TimepointVar → Nat),
    (∀ ρ' τ', Agree (stripAll g).1 ρ τ ρ' τ' → (stripAll g).2.dsl sig actAt ρ' τ') →
      g.dsl sig actAt ρ τ := by
  induction g with
  | all v g ih =>
    intro ρ τ h
    cases v with
    | msg x =>
      rw [dsl_all_msg]
      intro b _
      apply ih
      intro ρ' τ' ⟨h1, h2⟩
      apply h ρ' τ'
      refine ⟨fun y hy => ?_, fun j hj => h2 j (fun hm => hj (List.mem_cons_of_mem _ hm))⟩
      have hy1 : QVar.msg y ∉ (stripAll g).1 := fun hm => hy (List.mem_cons_of_mem _ hm)
      have hyx : y ≠ x := fun he => hy (by subst he; exact List.mem_cons_self ..)
      rw [h1 y hy1, updEnv_ne hyx]
    | time i =>
      intro n
      apply ih
      intro ρ' τ' ⟨h1, h2⟩
      apply h ρ' τ'
      refine ⟨fun y hy => h1 y (fun hm => hy (List.mem_cons_of_mem _ hm)), fun j hj => ?_⟩
      have hj1 : QVar.time j ∉ (stripAll g).1 := fun hm => hj (List.mem_cons_of_mem _ hm)
      have hji : j ≠ i := fun he => hj (by subst he; exact List.mem_cons_self ..)
      rw [h2 j hj1, updTime_ne hji]
  | _ => intro ρ τ h; exact h ρ τ ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- An existential block fails if its body fails in every environment that only changes
    the block's variables. -/
theorem not_dsl_of_stripEx (g : Formula) : ∀ (ρ : Var → Bytes) (τ : TimepointVar → Nat),
    (∀ ρ' τ', Agree (stripEx g).1 ρ τ ρ' τ' → ¬ (stripEx g).2.dsl sig actAt ρ' τ') →
      ¬ g.dsl sig actAt ρ τ := by
  induction g with
  | ex v g ih =>
    intro ρ τ h
    cases v with
    | msg x =>
      rw [dsl_ex_msg]
      rintro ⟨b, _, hb⟩
      refine ih (updEnv ρ x b) τ ?_ hb
      intro ρ' τ' ⟨h1, h2⟩
      apply h ρ' τ'
      refine ⟨fun y hy => ?_, fun j hj => h2 j (fun hm => hj (List.mem_cons_of_mem _ hm))⟩
      have hy1 : QVar.msg y ∉ (stripEx g).1 := fun hm => hy (List.mem_cons_of_mem _ hm)
      have hyx : y ≠ x := fun he => hy (by subst he; exact List.mem_cons_self ..)
      rw [h1 y hy1, updEnv_ne hyx]
    | time i =>
      rintro ⟨n, hn⟩
      refine ih ρ (updTime τ i n) ?_ hn
      intro ρ' τ' ⟨h1, h2⟩
      apply h ρ' τ'
      refine ⟨fun y hy => h1 y (fun hm => hy (List.mem_cons_of_mem _ hm)), fun j hj => ?_⟩
      have hj1 : QVar.time j ∉ (stripEx g).1 := fun hm => hj (List.mem_cons_of_mem _ hm)
      have hji : j ≠ i := fun he => hj (by subst he; exact List.mem_cons_self ..)
      rw [h2 j hj1, updTime_ne hji]
  | _ => intro ρ τ h; exact h ρ τ ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem dsl_conjuncts {ρ : Var → Bytes} {τ : TimepointVar → Nat} :
    ∀ (a : Formula), a.dsl sig actAt ρ τ → ∀ c ∈ conjuncts a, c.dsl sig actAt ρ τ := by
  intro a
  induction a with
  | and g h ihg ihh =>
    intro ha c hc
    simp only [conjuncts, List.mem_append] at hc
    exact hc.elim (ihg ha.1 c) (ihh ha.2 c)
  | _ => intro ha c hc; simp only [conjuncts, List.mem_singleton] at hc; subst hc; exact ha

theorem dsl_action {fa : Fact TheoryTerm} {i : TimepointVar} {ρ : Var → Bytes} {τ : TimepointVar → Nat} :
    (Formula.action fa i).dsl sig actAt ρ τ ↔ actAt (τ i) (actVal sig ρ fa) := by
  simp only [Formula.dsl, actVal]
  split <;> rfl

theorem termFits_val {ρ ρ' : Var → Bytes} {kn : Var → Bool} (hk : ∀ y, kn y = true → ρ' y = ρ y)
    (t : TheoryTerm) : termFits sig ρ kn t (t.ev sig ρ') = true := by
  unfold termFits
  by_cases hall : t.vars.all kn = true
  · simp only [hall, Bool.not_true, Bool.false_or, decide_eq_true_eq]
    exact Term.ev_congr' sig ρ' ρ t (fun y hy => hk y (List.all_eq_true.1 hall y hy))
  · simp [hall]

theorem argsFit_map {ρ ρ' : Var → Bytes} {kn : Var → Bool} (hk : ∀ y, kn y = true → ρ' y = ρ y) :
    ∀ ts : List TheoryTerm, argsFit sig ρ kn ts (ts.map (Term.ev sig ρ')) = true
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons, argsFit, Bool.and_eq_true]
    exact ⟨termFits_val hk t, argsFit_map hk ts⟩

/-- The action that an atom reads fits it, in an environment that agrees on the known
    variables. -/
theorem fits_actVal {ρ ρ' : Var → Bytes} {τ τ' : TimepointVar → Nat} {kn : Var → Bool}
    {kt : TimepointVar → Bool} (hk : ∀ y, kn y = true → ρ' y = ρ y) (ht : ∀ j, kt j = true → τ' j = τ j)
    (fa : Fact TheoryTerm) (j : TimepointVar) : fits sig ρ τ kn kt fa j (τ' j, actVal sig ρ' fa) = true := by
  unfold fits
  simp only [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · by_cases h : kt j = true
    · simp [h, ht j h]
    · simp [h]
  · unfold actVal
    split
    · next hK => simp [actFits, hK, termFits_val hk]
    · next hK => simp [actFits, hK, argsFit_map hk]

theorem mem_dedup {α : Type} [DecidableEq α] {a : α} : ∀ {l : List α}, a ∈ dedup l ↔ a ∈ l
  | [] => by simp [dedup]
  | b :: l => by
    simp only [dedup]
    split
    · next h => rw [mem_dedup]; constructor
                · exact List.mem_cons_of_mem _
                · intro hm
                  rcases List.mem_cons.1 hm with rfl | hm
                  · exact mem_dedup.1 h
                  · exact hm
    · simp [mem_dedup]

theorem msgPin_sound (hA : ∀ n a, actAt n a ↔ (n, a) ∈ acts) {ρ : Var → Bytes} {τ : TimepointVar → Nat}
    {inner : List QVar} {x : Var} {c : Formula} {C : List Bytes}
    (hC : msgPin sig acts ρ τ inner x c = some C) {ρ' : Var → Bytes} {τ' : TimepointVar → Nat}
    (hag : ∀ y, QVar.msg y ∉ inner → y ≠ x → ρ' y = ρ y)
    (hagt : ∀ j, QVar.time j ∉ inner → τ' j = τ j) (hc : c.dsl sig actAt ρ' τ') :
    ρ' x ∈ C := by
  cases c with
  | action fa j =>
    rw [dsl_action] at hc
    have hf : (τ' j, actVal sig ρ' fa) ∈ fitting sig acts ρ τ (knMsg inner x) (knTime' inner) fa j := by
      refine List.mem_filter.2 ⟨(hA _ _).1 hc, fits_actVal ?_ ?_ fa j⟩
      · intro y hy
        simp only [knMsg, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hy
        exact hag y (by simpa using hy.2) hy.1
      · intro j' hj'
        simp only [knTime', Bool.not_eq_true'] at hj'
        exact hagt j' (by simpa using hj')
    simp only [msgPin] at hC
    split at hC
    · next hK =>
      match hargs : fa.args, hC with
      | a :: _, hC =>
        obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hC
        refine List.mem_filterMap.2 ⟨_, hf, ?_⟩
        simp only [actVal, hK, ↓reduceIte, hargs, List.headD_cons, and_self]
        exact proj_pathTo sig x ρ' a p hp
    · next hK =>
      obtain ⟨⟨k, p⟩, hkp, rfl⟩ := Option.map_eq_some_iff.1 hC
      obtain ⟨a, ha, hp⟩ := pathIn_spec sig x fa.args hkp
      refine List.mem_filterMap.2 ⟨_, hf, ?_⟩
      simp only [actVal, hK, ↓reduceIte, List.getElem?_map, ha, Option.map_some]
      rw [ite_eq_left ⟨hK, trivial⟩]
      exact proj_pathTo sig x ρ' a p hp
  | eq s t =>
    simp only [msgPin] at hC
    simp only [Formula.dsl] at hc
    have key : ∀ s t : TheoryTerm, eqPin sig ρ inner x s t = some C → s.ev sig ρ' = t.ev sig ρ' →
        ρ' x ∈ C := by
      intro s t h hst
      unfold eqPin at h
      split at h
      · next hok =>
        obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hok
        obtain ⟨hx, hin⟩ := hok
        have h1 := proj_pathTo sig x ρ' s p hp
        rw [hst, Term.ev_congr' sig ρ' ρ t ?_] at h1
        · rw [h1]; simp
        intro z hz
        apply hag z
        · intro hm; have := hin z hz; simp [hm] at this
        · intro he; subst he; simp [hz] at hx
      · cases h
    cases h1 : eqPin sig ρ inner x s t with
    | some C' => rw [h1] at hC; simp only [Option.orElse_some, Option.some.injEq] at hC; subst hC; exact key s t h1 hc
    | none => rw [h1] at hC; simp only [Option.orElse_none] at hC; exact key t s hC hc.symm
  | _ => simp [msgPin] at hC

private theorem aliasAction_sound (hA : ∀ n a, actAt n a ↔ (n, a) ∈ acts)
    {ρ : Var → Bytes} {τ : TimepointVar → Nat} {t : TheoryTerm} {c : Formula} {C : List Bytes}
    (hC : aliasAction acts t c = some C) (hc : c.dsl sig actAt ρ τ) : t.ev sig ρ ∈ C := by
  cases c with
  | action fa j =>
    simp only [aliasAction] at hC
    split at hC
    · next h =>
      cases hC
      rw [dsl_action] at hc
      have ht : fa.args[fa.args.idxOf t]? = some t := by
        rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h.2), List.getElem_idxOf]
      refine List.mem_filterMap.2 ⟨_, (hA _ _).1 hc, ?_⟩
      simp [actVal, h.1, List.getElem?_map, ht, proj]
    · cases hC
  | _ => simp [aliasAction] at hC

private theorem basicPin_sound (hA : ∀ n a, actAt n a ↔ (n, a) ∈ acts)
    {ρ : Var → Bytes} {τ : TimepointVar → Nat} {inner : List QVar} {x : Var} {guards : List Formula}
    {C : List Bytes} (hC : basicPin sig acts ρ τ inner x guards = some C)
    {ρ' : Var → Bytes} {τ' : TimepointVar → Nat}
    (hag : ∀ y, QVar.msg y ∉ inner → y ≠ x → ρ' y = ρ y)
    (hagt : ∀ j, QVar.time j ∉ inner → τ' j = τ j)
    (hs : ∀ c ∈ guards, c.dsl sig actAt ρ' τ') : ρ' x ∈ C := by
  unfold basicPin at hC
  cases hp : guards.findSome? (msgPin sig acts ρ τ inner x) with
  | some C' =>
    rw [hp] at hC
    simp only [Option.orElse_some, Option.some.injEq] at hC
    subst C'
    obtain ⟨c, hc, h⟩ := List.exists_of_findSome?_eq_some hp
    exact msgPin_sound hA h hag hagt (hs c hc)
  | none =>
    rw [hp] at hC
    simp only [Option.orElse_none] at hC
    obtain ⟨c, hc, h⟩ := List.exists_of_findSome?_eq_some hC
    have pinned (t : TheoryTerm) (ht : guards.findSome? (aliasAction acts t) = some C) :
        t.ev sig ρ' ∈ C := by
      obtain ⟨a, ha, h'⟩ := List.exists_of_findSome?_eq_some ht
      exact aliasAction_sound hA h' (hs a ha)
    cases c with
    | eq s t =>
      have heq := hs _ hc
      simp only [Formula.dsl] at heq
      simp only [aliasPin] at h
      split at h
      · next he =>
        subst s
        rw [Term.ev] at heq
        exact heq.symm ▸ pinned t h
      · split at h
        · next he =>
          subst t
          rw [Term.ev] at heq
          exact heq ▸ pinned s h
        · cases h
    | _ => simp [aliasPin] at h

private theorem blockPin_sound (hd : BytesDisjoint)
    (hA : ∀ n a, actAt n a ↔ (n, a) ∈ acts)
    {ρ : Var → Bytes} {τ : TimepointVar → Nat} {inner : List QVar} {x : Var} {guards : List Formula}
    {C : List Bytes} {nf : Bool} (hC : blockPin sig acts ρ τ inner x guards nf = some C)
    {ρ' : Var → Bytes} {τ' : TimepointVar → Nat}
    (hag : ∀ y, QVar.msg y ∉ inner → y ≠ x → ρ' y = ρ y)
    (hagt : ∀ j, QVar.time j ∉ inner → τ' j = τ j)
    (hs : ∀ c ∈ guards, c.dsl sig actAt ρ' τ') (hn : nf = true → IsNormal sig (ρ' x)) :
    ρ' x ∈ C := by
  unfold blockPin at hC
  cases hp : basicPin sig acts ρ τ inner x guards with
  | some C' =>
    rw [hp] at hC; cases hC
    exact basicPin_sound hA hp hag hagt hs
  | none =>
    rw [hp, Option.orElse_none] at hC
    split at hC
    · next hi =>
      obtain ⟨hnf, hinv⟩ := Bool.and_eq_true_iff.mp hi
      have hk : ∀ y, knMsg inner x y = true → ρ' y = ρ y := by
        intro y hy
        simp only [knMsg, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hy
        exact hag y (by simpa using hy.2) hy.1
      have hproj := Replay.Multiset.project_sound sig hd hinv x (hn hnf) hk
      obtain ⟨c, hc, h⟩ := List.exists_of_findSome?_eq_some hC
      have hsat := hs c hc
      cases c with
      | action fa j =>
        rw [dsl_action] at hsat
        simp only [multisetPin] at h
        split at h
        · cases h
        · next hK =>
          obtain ⟨p, hpj, rfl⟩ := Option.map_eq_some_iff.mp h
          refine List.mem_flatMap.mpr ⟨(τ' j, actVal sig ρ' fa), ?_, ?_⟩
          · refine List.mem_filter.mpr ⟨(hA _ _).mp hsat, fits_actVal hk ?_ fa j⟩
            intro k hk'
            exact hagt k (by simpa [knTime'] using hk')
          · simp only [actVal, hK, ↓reduceIte]
            exact Replay.Multiset.selectArg_sound sig (fun a _ => hproj a) hpj
      | eq s t =>
        simp only [Formula.dsl] at hsat
        have key (a b : TheoryTerm) (he : a.ev sig ρ' = b.ev sig ρ')
            (hp : (if b.vars.all (knMsg inner x) then
              (Replay.Multiset.project sig ρ (knMsg inner x) x a).map fun p => p (b.ev sig ρ)
              else none) = some C) : ρ' x ∈ C := by
          split at hp
          · next hb =>
            obtain ⟨p, hpj, rfl⟩ := Option.map_eq_some_iff.mp hp
            rw [← Term.ev_congr' sig ρ' ρ b (fun y hy => hk y (List.all_eq_true.mp hb y hy)), ← he]
            exact hproj a p hpj
          · cases hp
        simp only [multisetPin] at h
        cases he : (if t.vars.all (knMsg inner x) then
            (Replay.Multiset.project sig ρ (knMsg inner x) x s).map fun p => p (t.ev sig ρ)
            else none) with
        | some C' => rw [he] at h; cases h; exact key s t hsat he
        | none => rw [he, Option.orElse_none] at h; exact key t s hsat.symm h
      | _ => simp [multisetPin] at h
    · cases hC

theorem timePin_sound (hA : ∀ n a, actAt n a ↔ (n, a) ∈ acts) {ρ : Var → Bytes} {τ : TimepointVar → Nat}
    {inner : List QVar} {i : TimepointVar} {c : Formula} {C : List Nat}
    (hC : timePin sig acts ρ τ inner i c = some C) {ρ' : Var → Bytes} {τ' : TimepointVar → Nat}
    (hagm : ∀ y, QVar.msg y ∉ inner → ρ' y = ρ y)
    (hag : ∀ j, QVar.time j ∉ inner → j ≠ i → τ' j = τ j) (hc : c.dsl sig actAt ρ' τ') :
    τ' i ∈ C := by
  cases c with
  | action fa j =>
    simp only [timePin] at hC
    split at hC
    · next hj =>
      subst hj
      simp only [Option.some.injEq] at hC
      subst hC
      rw [dsl_action] at hc
      refine List.mem_map.2 ⟨_, List.mem_filter.2 ⟨(hA _ _).1 hc, fits_actVal ?_ ?_ fa j⟩, rfl⟩
      · intro y hy
        simp only [knMsg', Bool.not_eq_true'] at hy
        exact hagm y (by simpa using hy)
      · intro j' hj'
        simp only [knTime, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hj'
        exact hag j' (by simpa using hj'.2) hj'.1
    · cases hC
  | teq a b =>
    simp only [timePin] at hC
    simp only [Formula.dsl] at hc
    split at hC
    · next h =>
      obtain ⟨rfl, hb, hnot⟩ := h
      simp only [Option.some.injEq] at hC; subst hC
      rw [hc, hag b (by simpa using hnot) hb]; simp
    · split at hC
      · next h =>
        obtain ⟨rfl, ha, hnot⟩ := h
        simp only [Option.some.injEq] at hC; subst hC
        rw [← hc, hag a (by simpa using hnot) ha]; simp
      · cases hC
  | _ => simp [timePin] at hC

theorem andS_eq (a : Option Bool) (b : Unit → Option Bool) : andS a b = and3 a (b ()) := by
  rcases a with _ | _ | _ <;> simp [andS, and3]

theorem orS_eq (a : Option Bool) (b : Unit → Option Bool) : orS a b = or3 a (b ()) := by
  rcases a with _ | _ | _ <;> simp [orS, or3]

theorem impS_eq (a : Option Bool) (b : Unit → Option Bool) : impS a b = imp3 a (b ()) := by
  rcases a with _ | _ | _ <;> simp [impS, imp3]

theorem and3_true {a b : Option Bool} (h : and3 a b = some true) : a = some true ∧ b = some true := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp_all [and3]

theorem and3_false {a b : Option Bool} (h : and3 a b = some false) : a = some false ∨ b = some false := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp_all [and3]

theorem or3_true {a b : Option Bool} (h : or3 a b = some true) : a = some true ∨ b = some true := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp_all [or3]

theorem or3_false {a b : Option Bool} (h : or3 a b = some false) : a = some false ∧ b = some false := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp_all [or3]

theorem qAll_true {α : Type} {f : α → Option Bool} :
    ∀ {xs : List α}, qAll f xs = some true → ∀ a ∈ xs, f a = some true
  | [], _ => by simp
  | b :: l, h => by
    rw [qAll, andS_eq] at h
    obtain ⟨h1, h2⟩ := and3_true h
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h1
    · exact qAll_true h2 a ha

theorem qAll_false {α : Type} {f : α → Option Bool} :
    ∀ {xs : List α}, qAll f xs = some false → ∃ a ∈ xs, f a = some false
  | [], h => by simp [qAll] at h
  | b :: l, h => by
    rw [qAll, andS_eq] at h
    rcases and3_false h with h1 | h2
    · exact ⟨b, List.mem_cons_self .., h1⟩
    · obtain ⟨a, ha, hfa⟩ := qAll_false h2
      exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

theorem qEx_true {α : Type} {f : α → Option Bool} :
    ∀ {xs : List α}, qEx f xs = some true → ∃ a ∈ xs, f a = some true
  | [], h => by simp [qEx] at h
  | b :: l, h => by
    rw [qEx, orS_eq] at h
    rcases or3_true h with h1 | h2
    · exact ⟨b, List.mem_cons_self .., h1⟩
    · obtain ⟨a, ha, hfa⟩ := qEx_true h2
      exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

theorem qEx_false {α : Type} {f : α → Option Bool} :
    ∀ {xs : List α}, qEx f xs = some false → ∀ a ∈ xs, f a = some false
  | [], _ => by simp
  | b :: l, h => by
    rw [qEx, orS_eq] at h
    obtain ⟨h1, h2⟩ := or3_false h
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h1
    · exact qEx_false h2 a ha

theorem quant_all_iff {α : Type} {xs : List α} {f : α → Option Bool} {P Q : α → Prop} {b : Bool}
    (hf : ∀ a ∈ xs, ∀ c, f a = some c → (P a ↔ c = true)) (hin : ∀ a ∈ xs, f a = some false → Q a)
    (hout : ∀ a, Q a → a ∉ xs → P a) (h : qAll f xs = some b) :
    (∀ a, Q a → P a) ↔ b = true := by
  cases b with
  | true =>
    simp only [iff_true]
    intro a hq
    by_cases ha : a ∈ xs
    · exact (hf a ha true (qAll_true h a ha)).2 rfl
    · exact hout a hq ha
  | false =>
    obtain ⟨a, ha, hfa⟩ := qAll_false h
    simp only [Bool.false_eq_true, iff_false]
    intro hall
    exact absurd ((hf a ha false hfa).1 (hall a (hin a ha hfa))) (by simp)

theorem quant_ex_iff {α : Type} {xs : List α} {f : α → Option Bool} {P Q : α → Prop} {b : Bool}
    (hf : ∀ a ∈ xs, ∀ c, f a = some c → (P a ↔ c = true)) (hin : ∀ a ∈ xs, f a = some true → Q a)
    (hout : ∀ a, Q a → a ∉ xs → ¬ P a) (h : qEx f xs = some b) :
    (∃ a, Q a ∧ P a) ↔ b = true := by
  cases b with
  | true =>
    obtain ⟨a, ha, hfa⟩ := qEx_true h
    simp only [iff_true]
    exact ⟨a, hin a ha hfa, (hf a ha true hfa).2 rfl⟩
  | false =>
    simp only [Bool.false_eq_true, iff_false, not_exists, not_and]
    intro a hq hp
    by_cases ha : a ∈ xs
    · exact absurd ((hf a ha false (qEx_false h a ha)).1 hp) (by simp)
    · exact hout a hq ha hp

theorem and3_spec {a b : Option Bool} {c : Bool} {P Q : Prop}
    (ha : ∀ v, a = some v → (P ↔ v = true)) (hb : ∀ v, b = some v → (Q ↔ v = true))
    (h : and3 a b = some c) : (P ∧ Q ↔ c = true) := by
  rcases a with _ | a <;> rcases b with _ | b
  · simp [and3] at h
  · have hQ := hb b rfl
    cases b <;> simp [and3] at h; subst h; simp [hQ]
  · have hP := ha a rfl
    cases a <;> simp [and3] at h; subst h; simp [hP]
  · have hP := ha a rfl; have hQ := hb b rfl
    cases a <;> cases b <;> simp [and3] at h <;> subst h <;> simp [hP, hQ]

theorem or3_spec {a b : Option Bool} {c : Bool} {P Q : Prop}
    (ha : ∀ v, a = some v → (P ↔ v = true)) (hb : ∀ v, b = some v → (Q ↔ v = true))
    (h : or3 a b = some c) : (P ∨ Q ↔ c = true) := by
  rcases a with _ | a <;> rcases b with _ | b
  · simp [or3] at h
  · have hQ := hb b rfl
    cases b <;> simp [or3] at h; subst h; simp [hQ]
  · have hP := ha a rfl
    cases a <;> simp [or3] at h; subst h; simp [hP]
  · have hP := ha a rfl; have hQ := hb b rfl
    cases a <;> cases b <;> simp [or3] at h <;> subst h <;> simp [hP, hQ]

theorem imp3_spec {a b : Option Bool} {c : Bool} {P Q : Prop}
    (ha : ∀ v, a = some v → (P ↔ v = true)) (hb : ∀ v, b = some v → (Q ↔ v = true))
    (h : imp3 a b = some c) : ((P → Q) ↔ c = true) := by
  rcases a with _ | a <;> rcases b with _ | b
  · simp [imp3] at h
  · have hQ := hb b rfl
    cases b <;> simp [imp3] at h; subst h; simp [hQ]
  · have hP := ha a rfl
    cases a <;> simp [imp3] at h; subst h; simp [hP]
  · have hP := ha a rfl; have hQ := hb b rfl
    cases a <;> cases b <;> simp [imp3] at h <;> subst h <;> simp [hP, hQ]

theorem iff3_spec {a b : Option Bool} {c : Bool} {P Q : Prop}
    (ha : ∀ v, a = some v → (P ↔ v = true)) (hb : ∀ v, b = some v → (Q ↔ v = true))
    (h : iff3 a b = some c) : ((P ↔ Q) ↔ c = true) := by
  unfold iff3 at h
  split at h
  · next u v =>
    simp only [Option.some.injEq] at h; subst h
    rw [ha u rfl, hb v rfl]
    cases u <;> cases v <;> simp
  · cases h

/-- The length argument from the AKA desynchronisation replay. -/
private theorem gap_impossible {a b v : Bytes} (ha : 2 ≤ (unionArgs a).length)
    (hb : (unionArgs b).length < (unionArgs a).length) : mkUnion [a, v] ≠ b := by
  intro h
  have hlen : (unionArgs a).length ≤
      (([a, v].flatMap unionArgs).mergeSort (fun p q => compare p q != .gt)).length := by
    rw [List.length_mergeSort]
    simp
  unfold mkUnion at h
  generalize ([a, v].flatMap unionArgs).mergeSort (fun p q => compare p q != .gt) = L at h hlen
  rcases L with _ | ⟨c, _ | ⟨d, rest⟩⟩
  · simp only [List.length_nil] at hlen; omega
  · simp only [List.length_cons, List.length_nil] at hlen; omega
  · subst b
    have flat : unionArgs (node "union" (c :: d :: rest)) = c :: d :: rest := by
      simp [unionArgs, node, BytesView.view?_pack]
    rw [flat] at hb
    exact (Nat.not_lt_of_ge hlen) hb

private theorem evalGap_sound {ρ : Var → Bytes} {τ : TimepointVar → Nat}
    {x : Var} {g : Formula} {b : Bool} (h : evalGap sig ρ x g = some b) :
    ((Formula.ex (.msg x) g).dsl sig actAt ρ τ ↔ b = true) := by
  unfold evalGap at h
  split at h
  · next s z t =>
    split at h
    · next ok =>
      obtain ⟨hm, hz, hs, ht⟩ := ok
      subst z
      rw [dsl_ex_msg]
      have fixed (v : Bytes) (u : TheoryTerm) (hu : x ∉ u.vars) :
          u.ev sig (updEnv ρ x v) = u.ev sig ρ :=
        Term.ev_congr' sig _ _ _ fun y hy => updEnv_ne (by rintro rfl; contradiction)
      have eqv (v : Bytes) :
          (Formula.eq (.app "union" [s, .var x]) t).dsl sig actAt (updEnv ρ x v) τ ↔
          Tamarin.app sig "union" [s.ev sig ρ, v] = t.ev sig ρ := by
        simp only [Formula.dsl, Term.ev, Term.evs_map, List.map_cons, List.map_nil,
                   fixed v s hs, fixed v t ht, updEnv, ↓reduceIte]
        unfold appN
        cases sig.nat <;> rfl
      simp only [eqv]
      dsimp only at h
      split at h
      · next bounds =>
        cases h
        simp only [Bool.false_eq_true, iff_false]
        rintro ⟨v, _, he⟩
        simp only [Tamarin.app, hm, Bool.true_and, decide_true, ↓reduceIte] at he
        exact gap_impossible bounds.1 bounds.2 he
      · split at h
        · next v hv =>
          split at h
          · next ok =>
            cases h
            rw [Bool.and_eq_true] at ok
            obtain ⟨hv', he⟩ := ok
            exact ⟨fun _ => rfl, fun _ => ⟨v, ⟨hv', fun _ => gapWitness_normal _ _ hv⟩, of_decide_eq_true he⟩⟩
          · cases h
        · cases h
    · cases h
  · cases h

private theorem evalNatSubterm_sound
    (hd : ∀ l : ByteArray, (Literal.literalToBytes l : Bytes).view? AppF = none)
    {a b : Bytes} {v : Bool} (h : evalNatSubterm sig a b = some v) :
    subtermOf sig a b ↔ v = true := by
  cases hn : sig.nat <;> cases hb : natOf? b <;>
    simp [evalNatSubterm, hn, hb] at h
  subst v
  constructor
  · intro hlt
    obtain ⟨m, n, ha, hb', hmn⟩ :=
      smaller_of_nat_subterm hd hn hlt (by simp [isNat, hb])
    rw [hb] at hb'
    cases hb'
    simp [ha, hmn]
  · intro lt
    cases ha : natOf? a <;> simp [ha] at lt
    unfold subtermOf
    simp only [hn, ↓reduceIte]
    split <;> exact .nat ha hb lt

private theorem belowArg_sound {a b : Bytes} {n : Nat} (h : belowArg a n b = true) :
    subtermOf sig a b := by
  induction n generalizing b with
  | zero => cases h
  | succ n ih =>
    rw [belowArg] at h
    split at h
    · next v hv =>
      obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
      have hcb : subtermOf sig c b := by
        unfold subtermOf
        split <;> split <;> exact .arg hv hc
      rw [Bool.or_eq_true] at he
      rcases he with eq | deeper
      · exact (of_decide_eq_true eq : a = c).symm ▸ hcb
      · have hac := ih deeper
        unfold subtermOf at hac hcb ⊢
        split <;> split <;> rename_i h₁ h₂ <;>
          simp only [h₁, h₂, ↓reduceIte] at hac hcb <;> exact .trans hac hcb
    · cases h

private theorem no_subterm_atom {a b : Bytes} (hv : (b.view? AppF).isNone = true)
    (hn : sig.nat = true → natOf? b = none) : ¬subtermOf sig a b := by
  intro h
  unfold subtermOf at h
  split at h <;> split at h <;>
    induction h <;> simp_all

private theorem excludesArg_descend {acs : List String} {a x y : Bytes}
    (h : StrictSubtermNAC acs x y) :
    ∀ n, excludesArg a n y = true → x ≠ a ∧ ∃ m, excludesArg a m x = true := by
  induction h with
  | arg hv hc =>
    rintro (_|n) hn
    · cases hn
    · simp only [excludesArg, hv, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hn
      obtain ⟨ne, sub⟩ := hn.2.2 _ hc
      exact ⟨ne, n, sub⟩
  | sum _ hv hmin hlt _ =>
    rintro (_|n) hn
    · cases hn
    · simp only [excludesArg, hv, Bool.and_eq_true, decide_eq_true_eq] at hn
      have := hn.2.1
      omega
  | nat _ hb _ =>
    rintro (_|n) hn <;> simp [excludesArg, isNat, hb] at hn
  | trans _ _ ih jh =>
    intro n hn
    obtain ⟨_, m, hm⟩ := jh n hn
    exact ih m hm

private theorem excludesArg_sound {a b : Bytes} {n : Nat} (h : excludesArg a n b = true) :
    ¬subtermOf sig a b := by
  intro hs
  have lifted : ∃ acs, StrictSubtermNAC acs a b := by
    unfold subtermOf at hs
    split at hs <;> split at hs
    · exact ⟨_, hs⟩
    · exact ⟨_, hs.toNAC⟩
    · exact ⟨_, strictSubtermNAC_union.mpr hs⟩
    · exact ⟨_, strictSubtermNAC_union.mpr hs.toN⟩
  obtain ⟨_, hs'⟩ := lifted
  exact (excludesArg_descend hs' n h).1 rfl

private theorem evalSubterm_sound
    (hd : ∀ l : ByteArray, (Literal.literalToBytes l : Bytes).view? AppF = none)
    {a b : Bytes} {v : Bool} (h : evalSubterm sig a b = some v) :
    subtermOf sig a b ↔ v = true := by
  unfold evalSubterm at h
  split at h
  · next hv => cases h; exact evalNatSubterm_sound hd hv
  · next hn =>
    split at h
    · next hv =>
      cases h
      have hnum (hs : sig.nat = true) : natOf? b = none := by
        cases hb : natOf? b <;> simp [evalNatSubterm, hs, hb] at hn ⊢
      exact iff_of_false (no_subterm_atom hv hnum) Bool.false_ne_true
    · split at h
      · next hp => cases h; exact iff_of_true (belowArg_sound hp) rfl
      · split at h
        · next he => cases h; exact iff_of_false (excludesArg_sound he) Bool.false_ne_true
        · cases h

/-- **The evaluator is sound**: a decisive answer is the truth. -/
theorem ev_sound (hd : BytesDisjoint)
    (hA : ∀ n a, actAt n a ↔ (n, a) ∈ acts) (φ : Formula) :
    ∀ (ρ : Var → Bytes) (τ : TimepointVar → Nat) (b : Bool), ev sig acts ρ τ φ = some b →
      (φ.dsl sig actAt ρ τ ↔ b = true) := by
  induction φ with
  | action fa i =>
    intro ρ τ b h
    simp only [ev, Option.some.injEq] at h; subst h
    simp only [Formula.dsl, decide_eq_true_eq]
    split
    · next hK => rw [hA]; simp [actVal, hK]
    · next hK => rw [hA]; simp [actVal, hK]
  | tless i j => intro ρ τ b h; simp only [ev, Option.some.injEq] at h; subst h; simp [Formula.dsl]
  | teq i j => intro ρ τ b h; simp only [ev, Option.some.injEq] at h; subst h; simp [Formula.dsl]
  | eq s t => intro ρ τ b h; simp only [ev, Option.some.injEq] at h; subst h; simp [Formula.dsl]
  | subterm s t =>
    intro ρ τ b h
    rw [ev] at h
    rw [Formula.dsl]
    exact evalSubterm_sound hd.app_lit h
  | true => intro ρ τ b h; simp only [ev, Option.some.injEq] at h; subst h; simp [Formula.dsl]
  | false => intro ρ τ b h; simp only [ev, Option.some.injEq] at h; subst h; simp [Formula.dsl]
  | not g ih =>
    intro ρ τ b h
    simp only [ev] at h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Formula.dsl, ih ρ τ v hv]
    cases v <;> simp
  | and g k ihg ihk =>
    intro ρ τ b h
    rw [ev, andS_eq] at h
    exact and3_spec (ihg ρ τ) (ihk ρ τ) h
  | or g k ihg ihk =>
    intro ρ τ b h
    rw [ev, orS_eq] at h
    exact or3_spec (ihg ρ τ) (ihk ρ τ) h
  | imp g k ihg ihk =>
    intro ρ τ b h
    rw [ev, impS_eq] at h
    exact imp3_spec (ihg ρ τ) (ihk ρ τ) h
  | iff g k ihg ihk =>
    intro ρ τ b h
    exact iff3_spec (ihg ρ τ) (ihk ρ τ) h
  | all v g ih =>
    intro ρ τ b h
    cases v with
    | msg x =>
      simp only [ev] at h
      split at h
      · cases h
      next hnot =>
      split at h
      · next C hC =>
        have hx : QVar.msg x ∉ (stripAll g).1 := by simpa using hnot
        rw [dsl_all_msg]
        refine quant_all_iff (fun a _ v hv => ih _ τ v (guardAll_some hv))
          (fun a ha hfa => ⟨(List.mem_filter.1 (mem_dedup.1 ha)).2,
            fun hn => guardAll_false hfa (decide_eq_true hn)⟩) ?_ h
        intro a hq ha
        have hnC : a ∉ C := fun hm => ha (mem_dedup.2 (List.mem_filter.2 ⟨hm, hq.1⟩))
        apply dsl_of_stripAll g (updEnv ρ x a) τ
        intro ρ' τ' ⟨h1, h2⟩
        unfold allGuards at hC
        split at hC
        · next a' ψ hcore =>
          rw [hcore]
          intro hant
          exfalso
          have hmem := blockPin_sound hd hA hC
            (fun y hy hyx => by rw [h1 y hy, updEnv_ne hyx]) h2 (dsl_conjuncts a' hant)
            (fun hnf => by rw [h1 x hx]; simpa [updEnv] using hq.2 (of_decide_eq_true hnf))
          rw [h1 x hx] at hmem
          simp [updEnv] at hmem
          exact hnC hmem
        · simp [blockPin, basicPin] at hC
      · split at h
        · next hv =>
          cases h
          obtain ⟨a, ha, he⟩ := qAll_false hv
          rw [dsl_all_msg]
          simp only [Bool.false_eq_true, iff_false]
          intro hall
          have hq : InDom sig x g a := ⟨(List.mem_filter.1 (mem_dedup.1 ha)).2,
            fun hn => guardAll_false he (decide_eq_true hn)⟩
          exact Bool.false_ne_true ((ih _ τ false (guardAll_some he)).mp (hall a hq))
        · cases h
    | time i =>
      simp only [ev] at h
      split at h
      · cases h
      next hnot =>
      split at h
      · next C hC =>
        obtain ⟨c, hcmem, hcC⟩ := List.exists_of_findSome?_eq_some hC
        have hi : QVar.time i ∉ (stripAll g).1 := by simpa using hnot
        simp only [Formula.dsl]
        have := quant_all_iff (Q := fun _ => True) (P := fun n => g.dsl sig actAt ρ (updTime τ i n))
          (fun a _ v hv => ih ρ _ v hv) (fun _ _ _ => trivial) ?_ h
        · simpa using this
        intro n _ hn
        have hn : n ∉ C := fun hm => hn (mem_dedup.2 hm)
        apply dsl_of_stripAll g ρ (updTime τ i n)
        intro ρ' τ' ⟨h1, h2⟩
        unfold allGuards at hcmem
        split at hcmem
        · next a' ψ hcore =>
          rw [hcore]
          intro hant
          exfalso
          have hcd := dsl_conjuncts a' hant c hcmem
          have hmem := timePin_sound hA hcC h1
            (fun j hj hji => by rw [h2 j hj, updTime_ne hji]) hcd
          rw [h2 i hi] at hmem
          simp [updTime] at hmem
          exact hn hmem
        · simp at hcmem
      · cases h
  | ex v g ih =>
    intro ρ τ b h
    cases v with
    | msg x =>
      simp only [ev] at h
      split at h
      · cases h
      next hnot =>
      split at h
      · next C hC =>
        have hx : QVar.msg x ∉ (stripEx g).1 := by simpa using hnot
        rw [dsl_ex_msg]
        refine quant_ex_iff (fun a _ v hv => ih _ τ v (guardEx_some hv))
          (fun a ha hfa => ⟨(List.mem_filter.1 (mem_dedup.1 ha)).2,
            fun hn => guardEx_true hfa (decide_eq_true hn)⟩) ?_ h
        intro a hq ha
        have hnC : a ∉ C := fun hm => ha (mem_dedup.2 (List.mem_filter.2 ⟨hm, hq.1⟩))
        apply not_dsl_of_stripEx g (updEnv ρ x a) τ
        intro ρ' τ' ⟨h1, h2⟩ hcore
        have hmem := blockPin_sound hd hA hC
          (fun y hy hyx => by rw [h1 y hy, updEnv_ne hyx]) h2 (dsl_conjuncts _ hcore)
          (fun hnf => by rw [h1 x hx]; simpa [updEnv] using hq.2 (of_decide_eq_true hnf))
        rw [h1 x hx] at hmem
        simp [updEnv] at hmem
        exact hnC hmem
      · split at h
        · next hv =>
          cases h
          obtain ⟨a, ha, he⟩ := qEx_true hv
          rw [dsl_ex_msg]
          simp only [iff_true]
          exact ⟨a, ⟨(List.mem_filter.1 (mem_dedup.1 ha)).2,
            fun hn => guardEx_true he (decide_eq_true hn)⟩, (ih _ τ true (guardEx_some he)).mpr rfl⟩
        · exact evalGap_sound h
    | time i =>
      simp only [ev] at h
      split at h
      · cases h
      next hnot =>
      split at h
      · next C hC =>
        obtain ⟨c, hcmem, hcC⟩ := List.exists_of_findSome?_eq_some hC
        have hi : QVar.time i ∉ (stripEx g).1 := by simpa using hnot
        simp only [Formula.dsl]
        have := quant_ex_iff (Q := fun _ => True) (P := fun n => g.dsl sig actAt ρ (updTime τ i n))
          (fun a _ v hv => ih ρ _ v hv) (fun _ _ _ => trivial) ?_ h
        · simpa using this
        intro n _ hn
        have hn : n ∉ C := fun hm => hn (mem_dedup.2 hm)
        apply not_dsl_of_stripEx g ρ (updTime τ i n)
        intro ρ' τ' ⟨h1, h2⟩ hcore
        have hcd := dsl_conjuncts _ hcore c hcmem
        have hmem := timePin_sound hA hcC h1
          (fun j hj hji => by rw [h2 j hj, updTime_ne hji]) hcd
        rw [h2 i hi] at hmem
        simp [updTime] at hmem
        exact hn hmem
      · cases h

theorem ev_true (hA : ∀ n a, actAt n a ↔ (n, a) ∈ acts) {φ : Formula} {ρ : Var → Bytes}
    {τ : TimepointVar → Nat} (h : ev sig acts ρ τ φ = some true)
    (hd : BytesDisjoint := by constructor <;> intros <;> with_unfolding_all rfl) : φ.dsl sig actAt ρ τ :=
  (ev_sound hd hA φ ρ τ true h).2 rfl

theorem ev_false (hA : ∀ n a, actAt n a ↔ (n, a) ∈ acts) {φ : Formula} {ρ : Var → Bytes}
    {τ : TimepointVar → Nat} (h : ev sig acts ρ τ φ = some false) (ht : φ.dsl sig actAt ρ τ)
    (hd : BytesDisjoint := by constructor <;> intros <;> with_unfolding_all rfl) : False := by
  simpa using (ev_sound hd hA φ ρ τ false h).1 ht

end Sound

/-! ## The actions of a generated theory's trace -/

section Via

variable [Bytes.Def] [ExecTrace.Def] {A : Type}
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]

def _root_.Tamarin.LAction.mapA {A B : Type} (g : A → B) : LAction A → LAction B
  | .K m => .K m
  | .user a => .user (g a)

/-- The actions of a trace, as data. -/
def actsOf (toSemantics : A → DFact) (tr : ExecTrace) : List (Nat × LAction DFact) :=
  (actionsOf (A := A) tr).map fun p => (p.1, LAction.mapA toSemantics p.2)

/-- Through `Action.ofSemantics?` and `Action.toSemantics`, which are inverse on the theory's
    actions, the model's action atoms are the trace's actions as data. -/
theorem actAtVia_iff (ofSemantics? : DFact → Option A) (toSemantics : A → DFact)
    (h1 : ∀ a, ofSemantics? (toSemantics a) = some a) (h2 : ∀ f a, ofSemantics? f = some a → toSemantics a = f)
    (tr : ExecTrace) : ∀ n x, actAtVia ofSemantics? tr n x ↔ (n, x) ∈ actsOf toSemantics tr := by
  intro n x
  simp only [actsOf, List.mem_map, Prod.mk.injEq]
  cases x with
  | K m =>
    simp only [actAtVia, actionAt_iff]
    constructor
    · intro h; exact ⟨(n, .K m), h, rfl, rfl⟩
    · rintro ⟨⟨k, a⟩, hm, rfl, ha⟩
      cases a with
      | K m' => simp only [LAction.mapA, LAction.K.injEq] at ha; subst ha; exact hm
      | user a => simp [LAction.mapA] at ha
  | user f =>
    simp only [actAtVia]
    split
    · next a ha =>
      rw [actionAt_iff]
      constructor
      · intro h; exact ⟨(n, .user a), h, rfl, by simp [LAction.mapA, h2 f a ha]⟩
      · rintro ⟨⟨k, a'⟩, hm, rfl, ha'⟩
        cases a' with
        | K m => simp [LAction.mapA] at ha'
        | user a' =>
          simp only [LAction.mapA, LAction.user.injEq] at ha'
          subst ha'
          rw [h1] at ha
          simp only [Option.some.injEq] at ha
          subst ha
          exact hm
    · next hnone =>
      simp only [false_iff, not_exists, not_and]
      rintro ⟨k, a'⟩ _ _ ha'
      cases a' with
      | K m => simp [LAction.mapA] at ha'
      | user a' =>
        simp only [LAction.mapA, LAction.user.injEq] at ha'
        subst ha'
        rw [h1] at hnone
        cases hnone

end Via

end TamarinDyLean
