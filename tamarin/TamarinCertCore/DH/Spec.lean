/-
  The attacker's normal deduction for Diffie-Hellman, `NDSpec.dh`.

  * `rules`: `ndRules` (the special rules, a construction rule per public symbol, among them
    `c_exp`, `c_mult`, `c_inv`, `c_one` and `c_DH_neutral`, the destruction rules of the stated
    equations, the element rules), and for a signature with Diffie-Hellman the 46 destruction
    rules of Tamarin's cached table (`dhRules`: the 45 rules `d_exp` and `d_inv` of
    `DH.dhTable`, `Cert/DH/Table.lean`). The table's five constructions are `ndRules`' own up
    to the names of their variables, so they are not added twice. With bilinear pairing,
    `BP.rules` adds the `d_pmult` and `d_em` rules derived from the exponent rows.
  * `hidden` makes scalars inaccessible to chains and treats `em` as terminal.
    The checker verifies these choices for all rules with `destrSub`.
  * `ctorOnly`: `ctorOnly` (pairs, the union) and, with Diffie-Hellman, the product `mult` and
    the inverse `inv` (`dhCtorOnly`), each if the attacker applies it and it is declared with
    its arity only. A `KU` node of a product or an inverse is no `Coerce` node and its factors
    (every sub-product, modulo the axioms) have earlier `KU` nodes: the thesis's N2 and N4,
    Tamarin's `illegalCoerce` for `isProduct` and `isInverse` and `requiresKU` of the flattened
    factors (`insertAction`, `Reduction.hs`).
  * `cond`: no edge from a `d_exp` node into a `d_exp` node (`DGraph.NoEdge dhNoEdge`), the
    first case of Tamarin's `forbiddenEdge` (`Constraint/Solver/Goals.hs`, "no edge from dexp
    to dexp KD premise … replaces the exp/noexp tags"). A `d_exp` node concludes a `KD` fact
    and has one `KD` premise, its first, so an edge between two of them goes into that premise.
    With bilinear pairing it also excludes edges from a `d_pmult` node to `d_pmult` or `d_em`.
    The condition also excludes forbidden exponentiation (`GInst.ForbiddenExp`, the thesis's N6, Tamarin's
    `hasForbiddenExp` for a power).

  For a signature without Diffie-Hellman or constructor-result rules the rules and the constructor-only symbols are those
  of `NDSpec.std` (`NDSpec.dh_rules_of_not_dh`, `NDSpec.dh_ctorOnly_of_not_dh`). The condition
  survives the removal of the last node (`NDSpec.dh_dropLastClosed`), which is what trace
  induction asks of a deduction.
-/
import TamarinCertCore.Induction
import TamarinCertCore.BP.Rules

set_option autoImplicit false

namespace Tamarin.Cert

open Tamarin.Semantics

/-- Tamarin's `isDExpRule`: a destruction rule named `_exp` (`IntrInfo (DestrRule "_exp" …)`). -/
def RuleRef.isDExp : RuleRef → Bool
  | .destr n => n == "_exp"
  | _ => false

/-- The scalar and pairing eliminators on points. -/
def RuleRef.isDScale : RuleRef → Bool
  | .destr n => n == "_pmult"
  | _ => false

def RuleRef.isDBP : RuleRef → Bool
  | .destr n => n == "_pmult" || n == "_em"
  | _ => false

/-- A power eliminator cannot feed another power eliminator. Similarly
    an acquired scaled point is used before its next known scalar is
    applied, whether the operation is scaling or pairing. -/
def dhNoEdge (r r' : RuleRef) : Bool :=
  (r.isDExp && r'.isDExp) || (r.isDScale && r'.isDBP)

/-- A destruction rule (its reference is `.destr _`). -/
def NRule.isDestr (r : NRule) : Bool :=
  match r.ref with
  | .destr _ => true
  | _ => false

/-- The destruction rules of Tamarin's cached Diffie-Hellman table, for a signature with
    Diffie-Hellman: the 45 rules `d_exp` and `d_inv`. -/
def dhRules (sig : Signature) : List NRule :=
  if sig.dh then DH.dhTable.filter NRule.isDestr else []

/-- The table's destruction rules are 45 rules `d_exp` and one `d_inv`. -/
theorem dhTable_destr_refs :
    (DH.dhTable.filter NRule.isDestr).map (·.ref) =
      List.replicate 45 (.destr "_exp") ++ [.destr "_inv"] := by decide

/-- The product and the inverse of Diffie-Hellman, as constructor-only symbols: for a signature
    with Diffie-Hellman, each if the attacker applies it and it is declared with its arity
    only (`soleArity`). -/
def dhCtorOnly (sig : Signature) : List FunctionSymbolName :=
  (if sig.dh && canApply sig "mult" 2 && soleArity sig "mult" 2 then ["mult"] else []) ++
    (if sig.dh && canApply sig "inv" 1 && soleArity sig "inv" 1 then ["inv"] else [])

/-- The multiset union is none of Diffie-Hellman's constructor-only symbols. -/
theorem union_not_mem_dhCtorOnly (sig : Signature) : "union" ∉ dhCtorOnly sig := by
  unfold dhCtorOnly; split <;> split <;> simp

/-- **The attacker's normal deduction for Diffie-Hellman** (see the module comment). -/
def NDSpec.dh : NDSpec where
  rules sig := ndRules sig ++ (dhRules sig ++ BP.rules sig)
  special _ _ h := List.mem_append_left _ <|
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  ctorOnly sig := Tamarin.Cert.ctorOnly sig ++ dhCtorOnly sig
  cond sig dg := unionCond sig dg ∧ dg.NoEdge dhNoEdge ∧
    (∀ g ∈ dg.nodes, ¬ g.ForbiddenExp sig) ∧ dg.NormalBP sig
  noEdge := fun _ => dhNoEdge
  hidden := [("exp", 1), ("pmult", 0), ("em", 0), ("em", 1)]
  noEdge_of_cond _ _ h := h.2.1
  unionElem sig _ hu h := h.1 ((List.mem_append.1 hu).resolve_right (union_not_mem_dhCtorOnly sig))
  forbidExp := true
  noForbidden _ _ _ h := h.2.2.1
  noForbiddenBP _ _ _ h := h.2.2.2

theorem NDSpec.dh_rules (sig : Signature) : NDSpec.dh.rules sig = ndRules sig ++ (dhRules sig ++ BP.rules sig) := rfl

theorem NDSpec.dh_ctorOnly (sig : Signature) :
    NDSpec.dh.ctorOnly sig = Tamarin.Cert.ctorOnly sig ++ dhCtorOnly sig := rfl

theorem NDSpec.dh_cond {F P : Type} [PubConst P] (sig : Signature) (dg : DGraph F P) :
    NDSpec.dh.cond sig dg =
      (unionCond sig dg ∧ dg.NoEdge dhNoEdge ∧
    (∀ g ∈ dg.nodes, ¬ g.ForbiddenExp sig) ∧ dg.NormalBP sig) := rfl

theorem NDSpec.dh_noEdge : NDSpec.dh.noEdge = fun _ => dhNoEdge := rfl

/-- Without Diffie-Hellman the rules are those of `NDSpec.std` … -/
theorem NDSpec.dh_rules_of_not_dh {sig : Signature} (h : sig.dh = false) (hres : resultRules sig = []) :
    NDSpec.dh.rules sig = NDSpec.std.rules sig := by
  simp [NDSpec.dh, NDSpec.std, dhRules, BP.rules, h, hres]

/-- … and so are the constructor-only symbols. -/
theorem NDSpec.dh_ctorOnly_of_not_dh {sig : Signature} (h : sig.dh = false) :
    NDSpec.dh.ctorOnly sig = NDSpec.std.ctorOnly sig := by
  simp [NDSpec.dh, NDSpec.std, dhCtorOnly, h]

/-- Every constructor-only symbol of `NDSpec.dh` is declared with a single arity. -/
theorem NDSpec.dh_soleArity {sig : Signature} {f : FunctionSymbolName}
    (h : f ∈ NDSpec.dh.ctorOnly sig) : ∃ n, soleArity sig f n = true := by
  simp only [NDSpec.dh, List.mem_append] at h
  rcases h with h | h
  · exact ⟨2, soleArity_of_ctorOnly h⟩
  · simp only [dhCtorOnly, List.mem_append] at h
    rcases h with h | h <;> split at h <;> simp only [List.mem_singleton, List.not_mem_nil] at h
    · rename_i hc; subst h; simp only [Bool.and_eq_true] at hc; exact ⟨2, hc.2⟩
    · rename_i hc; subst h; simp only [Bool.and_eq_true] at hc; exact ⟨1, hc.2⟩

variable {FN PN : Type} [PubConst PN]

/-- The condition holds on the prefixes of a graph. -/
theorem DGraph.NoEdge.take {ne : RuleRef → RuleRef → Bool} {dg : DGraph FN PN}
    (h : dg.NoEdge ne) (k : Nat) : (dg.take k).NoEdge ne := by
  intro e he g g' hg hg'
  obtain ⟨he, -⟩ := DGraph.mem_edges_take he
  exact h e he g g' (DGraph.getElem?_take_some hg).2 (DGraph.getElem?_take_some hg').2

/-- **The condition of `NDSpec.dh` survives the removal of the last node**: what trace
    induction asks of the deduction (`NDSpec.DropLastClosed`). -/
theorem NDSpec.dh_dropLastClosed (T : Theory) : NDSpec.dh.DropLastClosed FN PN T :=
  fun _ h => ⟨fun hu g hg => h.cond.1 hu g (List.mem_of_mem_take hg), DGraph.NoEdge.take h.cond.2.1 _,
    fun g hg => h.cond.2.2.1 g (List.mem_of_mem_take hg),
    fun i g hg hf => h.cond.2.2.2 i g (DGraph.getElem?_take_some hg).2 <|
      hf.mono (fun _ _ _ hk => (DGraph.kuConc_take.1 hk).2)⟩

end Tamarin.Cert
