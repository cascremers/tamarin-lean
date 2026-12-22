import TamarinShared.ProtocolProofs.GroundCrypto
import TamarinShared.DHExtras
import TamarinShared.Common

/-!
# Cancelling exponents in ground executions

`RootReducer.powers` merges nested powers but keeps `x*inv(x)` as it is, so a trace in which a
party raises a received value to `x` and later to `inv(x)` has two representatives for one
message. `RootReducer.dhGroup` computes in the group of exponents instead:

* A product or inverse is printed from its atoms with positive and negative exponents
  (`Term.dhPN`), after the atoms that occur on both sides cancel. The atoms are sorted by
  `GroundAC.ordered`.
* A power of a power multiplies the exponents. A power whose exponent is `1` is its base.

Each step is an instance of the equations of Diffie-Hellman (`dhEquations`), by the lemmas of
`NormaliseDH`. The functions here use structural recursion so that `decide +kernel` can
evaluate them; `pn` is `Term.dhPN` written that way.
-/

namespace Tamarin.Semantics.GroundExecution.RootReducer
open Tamarin.Semantics

variable {E : List Equation}

/-! ## Products with two arguments -/

mutual
  /-- Every product has two arguments (`Term.DHBinary`), as a check. -/
  def dhBinary : Message → Bool
    | .app f xs => (f != "mult" || xs.length == 2) && dhBinaryList xs
    | _ => true
  def dhBinaryList : List Message → Bool
    | [] => true
    | x :: xs => dhBinary x && dhBinaryList xs
end

theorem dhBinaryList_iff (xs : List Message) : dhBinaryList xs = true ↔ ∀ a ∈ xs, dhBinary a = true := by
  induction xs with
  | nil => simp [dhBinaryList]
  | cons x xs ih => simp [dhBinaryList, ih]

theorem dhBinary_sound (m : Message) (h : dhBinary m = true) : m.DHBinary := by
  induction m using Semantics.Msg.ind with
  | hpub p => exact .pub p
  | hfresh n => exact .fresh n
  | happ f args ih =>
    simp only [dhBinary, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
      dhBinaryList_iff] at h
    exact .app f args (fun hf => h.1.resolve_left (fun hn => hn hf))
      (fun a ha => ih a ha (h.2 a ha))

/-! ## Atoms with positive and negative exponents -/

mutual
  /-- `Term.dhPN` by structural recursion. -/
  def pn : Message → List Message × List Message
    | .app f xs =>
      if f = "mult" then pnList xs
      else if f = "inv" ∧ xs.length = 1 then ((pnList xs).2, (pnList xs).1)
      else if f = "one" ∧ xs.length = 0 then ([], [])
      else ([.app f xs], [])
    | m => ([m], [])
  def pnList : List Message → List Message × List Message
    | [] => ([], [])
    | x :: xs => ((pn x).1 ++ (pnList xs).1, (pn x).2 ++ (pnList xs).2)
end

theorem pn_eq (m : Message) : pn m = m.dhPN := by
  induction m using Semantics.Msg.ind with
  | hpub p => simp [pn, Term.dhPN]
  | hfresh n => simp [pn, Term.dhPN]
  | happ f args ih =>
    have hl : pnList args = (args.flatMap fun a => a.dhPN.1, args.flatMap fun a => a.dhPN.2) := by
      induction args with
      | nil => rfl
      | cons x xs ihx =>
        simp only [pnList, List.flatMap_cons, ih x (by simp),
          ihx (fun a ha => ih a (List.mem_cons_of_mem _ ha))]
    by_cases h1 : f = "mult"
    · subst h1
      rw [dhPN_mult, ← hl]
      simp [pn]
    by_cases h2 : f = "inv" ∧ args.length = 1
    · obtain ⟨rfl, hlen⟩ := h2
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hlen
      rw [dhPN_inv]
      simp only [pnList, ih y (by simp), List.append_nil] at hl ⊢
      simp [pn, pnList, ih y (by simp)]
    by_cases h3 : f = "one" ∧ args.length = 0
    · obtain ⟨rfl, hlen⟩ := h3
      obtain rfl := List.length_eq_zero_iff.1 hlen
      rw [dhPN_one]
      simp [pn]
    · rw [dhPN_atom h1 h2 h3]
      have h3' : ¬ (f = "one" ∧ args = []) := fun h => h3 ⟨h.1, by simp [h.2]⟩
      simp [pn, h1, h2, h3']

/-! ## Cancelling and sorting atoms -/

/-- Remove the atoms that occur in both lists, counted with multiplicity. -/
def cancel : List Message → List Message → List Message × List Message
  | [], N => ([], N)
  | p :: P, N =>
    if p ∈ N then cancel P (N.erase p)
    else ((p :: (cancel P N).1), (cancel P N).2)

theorem cancel_perm : ∀ (P N : List Message),
    (P ++ (cancel P N).2).Perm ((cancel P N).1 ++ N)
  | [], N => by simp [cancel]
  | p :: P, N => by
    unfold cancel
    split
    · rename_i hp
      have ih := cancel_perm P (N.erase p)
      have hN : N.Perm (p :: N.erase p) := List.perm_cons_erase hp
      exact (ih.cons p).trans (List.perm_middle.symm.trans (hN.append_left _).symm)
    · exact (cancel_perm P N).cons p

/-- Insert into a list sorted by `GroundAC.ordered`. -/
def insertOrdered (x : Message) : List Message → List Message
  | [] => [x]
  | y :: ys => if GroundAC.ordered x y then x :: y :: ys else y :: insertOrdered x ys

/-- Insertion sort by `GroundAC.ordered`. -/
def sortOrdered : List Message → List Message
  | [] => []
  | x :: xs => insertOrdered x (sortOrdered xs)

theorem insertOrdered_perm (x : Message) : ∀ l : List Message, (insertOrdered x l).Perm (x :: l)
  | [] => .refl _
  | y :: ys => by
    unfold insertOrdered
    split
    · exact .refl _
    · exact ((insertOrdered_perm x ys).cons y).trans (List.Perm.swap x y ys)

theorem sortOrdered_perm : ∀ l : List Message, (sortOrdered l).Perm l
  | [] => .refl _
  | x :: xs => (insertOrdered_perm x _).trans ((sortOrdered_perm xs).cons x)

/-! ## The printed form of a quotient -/

/-- The quotient of the products of two lists of atoms: `1`, a product, the inverse of a
product, or a product times the inverse of a product. -/
def groupPrint : List Message → List Message → Message
  | [], [] => .app "one" []
  | p :: P, [] => Flat.chain "mult" (p :: P)
  | [], n :: N => .app "inv" [Flat.chain "mult" (n :: N)]
  | p :: P, n :: N => .app "mult" [Flat.chain "mult" (p :: P), .app "inv" [Flat.chain "mult" (n :: N)]]

section
variable (hE : ∀ r ∈ dhEquations, r ∈ E)
include hE

theorem groupPrint_sound : ∀ P N : List Message, Tamarin.EqE E (quot P N) (groupPrint P N)
  | [], [] => EqE.quot_groupMsg hE GroundAC.ordered [] []
  | p :: P, [] => EqE.quot_groupMsg hE GroundAC.ordered (p :: P) []
  | [], n :: N => EqE.quot_groupMsg hE GroundAC.ordered [] (n :: N)
  | p :: P, n :: N =>
    EqE.mul2 (EqE.chain_prodL hE (L := p :: P) (by simp)).symm
      (EqE.inv1 (EqE.chain_prodL hE (L := n :: N) (by simp)).symm)

end

/-- A product or inverse in the group of exponents, if its products have two arguments. -/
def groupForm (f : String) (xs : List Message) : Option Message :=
  if dhBinary (.app f xs) then
    let c := cancel (pn (.app f xs)).1 (pn (.app f xs)).2
    some (groupPrint (sortOrdered c.1) (sortOrdered c.2))
  else none

theorem groupForm_sound (hE : ∀ r ∈ dhEquations, r ∈ E) {f : String} {xs : List Message}
    {r : Message} (h : groupForm f xs = some r) : Tamarin.EqE E (.app f xs) r := by
  unfold groupForm at h
  split at h
  · rename_i hb
    obtain rfl := Option.some.inj h
    rw [pn_eq]
    have h1 := EqE.dhPN hE (dhBinary_sound _ hb)
    have h2 := EqE.quot_perm hE (cancel_perm (Term.dhPN (.app f xs : Message)).1
      (Term.dhPN (.app f xs : Message)).2)
    refine ((h1.trans h2).trans (EqE.quot_perm hE ?_)).trans (groupPrint_sound hE _ _)
    exact ((sortOrdered_perm _).append_left _).trans ((sortOrdered_perm _).symm.append_right _)
  · cases h

/-- A product or inverse in the group form, else as the underlying reducer has it. -/
def groupOr (base : RootReducer E) (f : String) (xs : List Message) : Message :=
  (groupForm f xs).getD (base.reduce f xs)

private theorem base_eqE (base : RootReducer E) (f : String) (xs : List Message) :
    Tamarin.EqE E (base.reduce f xs) (.app f xs) :=
  (TamarinDyLean.eqE_iff E).1 (Msg.cls_eq_iff.mp (base.sound f xs))

theorem groupOr_sound (base : RootReducer E) (hE : ∀ r ∈ dhEquations, r ∈ E)
    (f : String) (xs : List Message) :
    Tamarin.EqE E (.app f xs) (groupOr base f xs) := by
  unfold groupOr
  cases h : groupForm f xs with
  | none => exact (base_eqE base f xs).symm
  | some r => exact groupForm_sound hE h

/-! ## The reducer -/

/-- The value of `dhGroup` at the root, before its soundness is shown. -/
def dhGroupReduce (base : RootReducer E) (f : String) (xs : List Message) : Message :=
  if f = "mult" ∨ f = "inv" then groupOr base f xs
  else match f, xs with
    | "exp", [.app "exp" [x, y], z] =>
      if groupOr base "mult" [y, z] = .app "one" [] then x
      else .app "exp" [x, groupOr base "mult" [y, z]]
    | "exp", [x, .app "one" []] => x
    | _, _ => base.reduce f xs

theorem dhGroupReduce_sound (base : RootReducer E) (hE : ∀ r ∈ dhEquations, r ∈ E)
    (f : String) (xs : List Message) : Tamarin.EqE E (dhGroupReduce base f xs) (.app f xs) := by
  unfold dhGroupReduce
  split
  · exact (groupOr_sound base hE f xs).symm
  · split
    · rename_i x y z _
      have h1 : Tamarin.EqE E (.app "exp" [.app "exp" [x, y], z])
          (.app "exp" [x, groupOr base "mult" [y, z]]) :=
        (EqE.dh_exp hE x y z).trans (EqE.exp2 (.refl x) (groupOr_sound base hE "mult" [y, z]))
      split
      · rename_i hone
        rw [hone] at h1
        exact (h1.trans (EqE.dh_exp_one hE x)).symm
      · exact h1.symm
    · rename_i x _ _
      exact (EqE.dh_exp_one hE x).symm
    · exact base_eqE base _ _

/-- Products and inverses in the group of exponents; powers of powers multiply their
exponents, and a power to `1` is its base. Other applications as `base` has them. -/
def dhGroup (base : RootReducer E) (hE : ∀ r ∈ dhEquations, r ∈ E) : RootReducer E where
  reduce := dhGroupReduce base
  sound f xs := Msg.cls_eq_iff.mpr ((TamarinDyLean.eqE_iff E).2 (dhGroupReduce_sound base hE f xs))

end Tamarin.Semantics.GroundExecution.RootReducer
