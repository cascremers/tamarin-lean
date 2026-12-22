/-
  Proof steps, their execution and the completeness theorem for each step.

  `Step` collects the steps of `Cert/FormulaSteps.lean`, `Cert/NodeSteps.lean`,
  `Cert/Merge.lean`, `Cert/Chains.lean`, `Cert/NormalSteps.lean`, `Cert/FreshOrder.lean`,
  `Cert/Injective.lean`, `Cert/InjMono.lean`, `Cert/MoreSteps.lean`, `Cert/EvalAtoms.lean`,
  `Cert/PairKU.lean`, `Cert/GuardEq.lean`, `Cert/Disj.lean`, `Cert/DisjFactor.lean`, `Cert/SameAs.lean`,
  `Cert/UnionChain.lean`, `Cert/UnionElem.lean` and `Cert/Source.lean`, and
  `Step.applyU` applies one, with the unifier that the checker is given (`Unifier`,
  `Cert/AC/Unify.lean`), the theory's tables (`Tabs`: the rules and the conditions on them
  that steps check, computed once per check by `Tabs.of`) and a table of certified sources
  for the step `source`
  (`Cert/Source.lean`; the checker `checkS` of `Cert/SourceCert.lean` builds the table from
  the certificate). Every contradiction is a step without cases (the empty disjunction, a
  failed unification, a cycle), so a certificate has no other leaves.

  `Step.complete`: every step is complete with the tables `Tabs.of ND T`, for every deduction
  `ND` of the attacker (`NDSpec`, `Cert/DGraph.lean`), for a sound unifier (`Unifier.Sound`), the facts
  about the equational theory (`EqFacts`, `Cert/System.lean`) and a table of certified
  sources (`Source.OK`). The certificate theorem is `holds_of_certS`
  (`Cert/SourceCert.lean`).

  Without AC and commutative symbols the unifier is syntactic unification (`synUnifier`),
  and `EqFacts.of_sigCert` proves the facts about the equational theory for the signatures
  of `sigCertOk` with confluent equations.
-/
import TamarinCertCore.NatSplit
import TamarinCertCore.PairKU
import TamarinCertCore.Disj
import TamarinCertCore.DisjFactor
import TamarinCertCore.Injective
import TamarinCertCore.InjMono
import TamarinCertCore.SameAs
import TamarinCertCore.Source
import TamarinCertCore.UnionChain
import TamarinCertCore.GuardEq
import TamarinCertCore.UnionElem
import TamarinCertCore.ForbiddenExp

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-- The steps of a certificate. -/
inductive Step where
  | conj (g : GF)
  | disj (g : GF)
  | ex (g : GF) (ys : List QVar)
  | all (g : GF) (ms : List (Var × TheoryTerm)) (ts : List (TimepointVar × TimepointVar))
  | action (fa : Semantics.Fact TheoryTerm) (i : TimepointVar) (cases : List RuleCase)
  | actionAt (fa : Semantics.Fact TheoryTerm) (i : TimepointVar) (cases : List Nat)
  | premise (i : TimepointVar) (v : Nat) (cases : List RuleCase)
  | kuPremise (i : TimepointVar) (v : Nat) (vk : TimepointVar)
  | eq (s t : TheoryTerm)
  | cyclic (i : TimepointVar)
  | merge (why : Same) (i j : TimepointVar)
  | nodeUnify (i : TimepointVar)
  /-- Merge the node constraints for each node variable of `is` and keep the unifiers of
      all their facts together as the pending disjunction `id` (`nodeUnifyDeferStep`). -/
  | nodeUnifyDefer (is : List TimepointVar) (id : Nat)
  | clashIn (e1 e2 : NodePos × NodePos)
  | clashLin (e1 e2 : NodePos × NodePos)
  | kdPremise (i : TimepointVar) (v : Nat) (vl : TimepointVar) (y : Var)
  | chain (c p : NodePos) (direct : Bool) (cases : List RuleCase)
  /-- The chain `c ⇝ p` from a union `KD(t1 ++ … ++ tn)`: the direct case if `direct`, and
      one case per component of `comps` through the new node `j` of `_union`; `known` gives
      the earlier `KU` actions of message-variable components with an exact case, `loose` the
      new variable and disjunction number of the others, whose case concludes an element of
      the component (`unionChainStep`). -/
  | unionChain (c p : NodePos) (direct : Bool) (j : TimepointVar) (comps : List TheoryTerm)
      (known : List (Var × TimepointVar)) (loose : List (Var × Var × Nat))
  /-- The membership disjunction `id` of the union hop `j`, split over the components `comps`
      of the union (`elemSplitStep`). -/
  | elemSplit (j : TimepointVar) (id : Nat) (comps : List TheoryTerm)
  /-- The union hop `j` with membership disjunction `id` comes before the action `KU` of the
      union at `k` (`elemKdKuOrderStep`). -/
  | elemKdKuOrder (j : TimepointVar) (id : Nat) (k : TimepointVar)
  | forbiddenKD (i : TimepointVar) (t : TheoryTerm)
  /-- The node `i` with the premises `KD(a)`, `KU(b)` and the conclusion `KD(c ^ d)` is a
      forbidden exponentiation (`forbiddenExpStep`). -/
  | forbiddenExp (i : TimepointVar) (a b c d : TheoryTerm)
  /-- Redundant point scaling or exponentiation of a known pairing. -/
  | forbiddenBP (i : TimepointVar) (a b c d : TheoryTerm)
  /-- Add an equality witnessed by an explicit chain of equation instances. -/
  | guardEq (l r : TheoryTerm) (uses : List EqUse)
  /-- A term of the node `i` has the subterm `t`, an instance by `σ` of the left side of
      the rewriting rule `k` (N1). -/
  | nonNormal (i : TimepointVar) (t : TheoryTerm) (k : Nat) (σ : Subst)
  | kdKuOrder (i j : TimepointVar) (m : TheoryTerm)
  | impossibleChain (c p : NodePos)
  | freshOrder (i j : TimepointVar) (x : Var) (route : List TimepointVar)
  /-- Premise `pi` of node `i` and premise `pj` of node `j` are instances of an injective
      fact with the same first term: their terms at the constant position `pos` are equal. -/
  | injConst (i : TimepointVar) (pi : Nat) (j : TimepointVar) (pj pos : Nat)
  /-- The edge `e` carries an injective fact, and node `j` has an instance of it with the same
      first term (premise or conclusion `idx`): `j` is not between the edge's nodes. -/
  | injOrder (e : NodePos × NodePos) (j : TimepointVar) (prem : Bool) (idx : Nat) (kind : Option Bool)
  /-- Premise `pi` of node `i` and premise `pj` of node `j` are instances of an injective
      fact with the same first term, monotone at position `pos` (strictly or not, increasing
      or, with `dec`, decreasing): the nodes are one (`eqNode`), `i` is before `j` (`less`),
      or `j` is before `i` (`greater`). -/
  | injMono (i : TimepointVar) (pi : Nat) (j : TimepointVar) (pj pos : Nat) (strict dec : Bool)
      (out : MonoOut)
  /-- Premise `pi` of node `i` and premise `pj` of node `j` are instances of an injective
      fact with the same first term, strictly monotone at position `pos` (increasing or, with
      `dec`, decreasing), and the nodes are ordered: their terms at `pos` differ. -/
  | injNeq (i : TimepointVar) (pi : Nat) (j : TimepointVar) (pj pos : Nat) (dec : Bool)
  | rename (pM : List (Var × Var)) (pT : List (TimepointVar × TimepointVar))
  | lessAtom (i j : TimepointVar)
  | counter (goal : Option (TheoryTerm × TheoryTerm))
  | forcePart (s u : TheoryTerm)
  | excludeSubterm (s t u : TheoryTerm)
  | partSplit (s t : TheoryTerm) (xs : List TheoryTerm)
  | natSplit (s t : TheoryTerm) (x d : Var)
  | neqSplit (i j : TimepointVar)
  | negLess (i j : TimepointVar)
  | eval (g : GF) (vals : List (GAtom × Bool))
  | pairKU (i vk : TimepointVar) (t : TheoryTerm)
  | norm (g : GF)
  | disjSplit (id : Nat) (picks : List AltPick) (groups : List (List Nat))
  /-- Factor what the alternatives of the disjunction `id` share: the bindings `σ` to terms
      over the new variables `W` (`μs`: their terms in each alternative), and the pairs `ids`
      of variables that every alternative binds to one term. -/
  | disjFactor (id : Nat) (σ : Subst) (ids : List (Var × Var)) (W : List Var) (μs : List Subst)
  /-- Replace the alternative `k` of the disjunction `id` by its unifiers, its locals renamed
      by `ren` (`disjExpandStep`). -/
  | disjExpand (id k : Nat) (ren : List (Var × Var))
  /-- Apply the step `s`; for each `(j, i, ρ)` in `refs`, its case `j` is discharged by its
      case `i`: renamed by `ρ`, the system of `j` is the system of `i` modulo the axioms
      (`sameAsStep`). The certificate has subtrees for the other cases only. -/
  | sameAs (s : Step) (refs : List (Nat × Nat × List (Var × Var)))
  /-- Apply a certified source of the table to a premise or action goal (`applySource`). -/
  | source (a : SrcApp)
  deriving Repr

/-- Test monotonicity once per queried position and direction. -/
structure MonoTable where
  run : MonoCheck

def monoTable (T : Theory) (rs : List NRule) (fo : Bool) : MonoTable :=
  ⟨injMono T rs fo⟩

private abbrev MonoKey := String × Nat × Nat × Bool × Bool

private def monoKeys (rs : List NRule) : List MonoKey :=
  let tags := Std.HashSet.ofList (rs.flatMap fun r =>
    r.rule.conclusions.map fun f => (f.name, f.args.length))
  tags.toList.flatMap fun (name, ar) =>
    (List.range ar).flatMap fun pos =>
      [(name, ar, pos, false, false), (name, ar, pos, true, false),
       (name, ar, pos, false, true), (name, ar, pos, true, true)]

-- Both the index and each entry are lazy. Unindexed queries use exactly
-- the same test, so correctness does not require coverage of the key set.
private def indexedMono (T : Theory) (rs : List NRule) (fo : Bool) : MonoTable :=
  let test := injMono T rs fo
  let table := Thunk.mk fun _ =>
    (Std.HashMap.unitOfList (monoKeys rs)).map fun (name, ar, pos, strict, dec) _ =>
      Thunk.mk fun _ => test name ar pos strict dec
  ⟨fun name ar pos strict dec =>
      match table.get[(name, ar, pos, strict, dec)]? with
      | some v => v.get
      | none => test name ar pos strict dec⟩

@[csimp] private theorem monoTable_eq : monoTable = indexedMono := by
  funext T rs fo
  unfold monoTable indexedMono
  congr 1
  funext name ar pos strict dec
  simp only [Thunk.get, Std.HashMap.getElem?_map]
  cases (Std.HashMap.unitOfList (monoKeys rs))[(name, ar, pos, strict, dec)]? <;> rfl

/-- The theory's tables that the steps use, computed once per check (`Tabs.of`): the rules
    with the message-deduction rules, the conditions on the rules that steps check, and the
    constructor-only symbols of the attacker's deduction. -/
structure Tabs where
  rs : List NRule
  freshWF : Bool
  kuActsConcs : Bool
  kuConcsActs : Bool
  kdShape : Bool
  frOnly : Bool
  destrSub : Bool
  ctorOnly : List FunctionSymbolName
  noEdge : RuleRef → RuleRef → Bool
  hidden : List (FunctionSymbolName × Nat)
  forbidExp : Bool
  mono : MonoTable

/-- The tables of a theory, for the attacker's deduction `ND`. -/
def Tabs.of (ND : NDSpec) (T : Theory) : Tabs :=
  let rs := dgRules ND T
  let fo := Cert.frOnly ND T
  ⟨rs, Cert.freshWF ND T, Cert.kuActsConcs ND T, Cert.kuConcsActs ND T,
    Cert.kdShape ND T, fo, Cert.destrSub ND T, ND.ctorOnly T.sig, ND.noEdge T.sig, ND.hiddenFor T.sig,
    ND.forbidExp, monoTable T rs fo⟩

/-- Apply a step to a system, with the unifier `U`, the theory's tables `C` (`Tabs.of ND T`)
    and the table `tbl` of sources: the cases, or `none` if the step does not apply. -/
def Step.applyU (U : Unifier) (T : Theory) (C : Tabs) (tbl : List Source) :
    Step → System → Option (List System)
  | .conj g => conjStep g
  | .disj g => disjStep g
  | .ex g ys => exStep g ys
  | .all g ms ts => allStep T g ms ts
  | .action fa i cases => actionStep U T C.rs fa i cases
  | .actionAt fa i cases => actionAtStep U T fa i cases
  | .premise i v cases => premiseStep U T C.rs i v cases
  | .kuPremise i v vk => kuPremiseStep C.kuConcsActs i v vk
  | .eq s t => eqStep U T s t
  | .cyclic i => cyclicStep i
  | .merge why i j => mergeStep T C.kuActsConcs why i j
  | .nodeUnify i => nodeUnifyStep U i
  | .nodeUnifyDefer is id => nodeUnifyDeferStep U is id
  | .clashIn e1 e2 => clashInStep e1 e2
  | .clashLin e1 e2 => clashLinStep e1 e2
  | .kdPremise i v vl y => kdPremiseStep C.kdShape i v vl y
  | .chain c p direct cases => chainStep U T C.rs C.noEdge c p direct cases
  | .unionChain c p direct j comps known loose =>
    unionChainStep U T C.rs C.kuActsConcs C.ctorOnly c p direct j comps known loose
  | .elemSplit j id comps => elemSplitStep U T C.ctorOnly j id comps
  | .elemKdKuOrder j id k => elemKdKuOrderStep T C.kuActsConcs C.ctorOnly j id k
  | .forbiddenKD i t => forbiddenKDStep T i t
  | .forbiddenExp i a b c d => forbiddenExpStep T C.forbidExp i a b c d
  | .forbiddenBP i a b c d => forbiddenBPStep T C.forbidExp C.kuActsConcs i a b c d
  | .guardEq l r uses => guardEqStep T l r uses
  | .nonNormal i t k σ => nonNormalStep T i t k σ
  | .kdKuOrder i j m => kdKuOrderStep T C.kuActsConcs i j m
  | .impossibleChain c p => impossibleChainStep C.hidden C.destrSub c p
  | .freshOrder i j x route => freshOrderStep U C.freshWF i j x route
  | .injConst i pi j pj pos => injConstStep U C.rs C.frOnly i pi j pj pos
  | .injOrder e j prem idx kind => injOrderStep U C.rs C.frOnly e j prem idx kind
  | .injMono i pi j pj pos strict dec out => injMonoStepWith T C.mono.run i pi j pj pos strict dec out
  | .injNeq i pi j pj pos dec => injNeqStepWith C.mono.run i pi j pj pos dec
  | .rename pM pT => renameStep pM pT
  | .lessAtom i j => lessAtomStep i j
  | .partSplit s t xs => partSplitStep T s t xs
  | .counter goal => fun Γ => counterStep T goal Γ
  | .forcePart s u => forcePartStep T s u
  | .excludeSubterm s t u => excludeSubtermStep T s t u
  | .natSplit s t x d => natSplitStep T s t x d
  | .neqSplit i j => neqSplitStep i j
  | .negLess i j => negLessStep i j
  | .eval g vals => evalStep U T g vals
  | .pairKU i vk t => pairKUStep T C.ctorOnly C.kuActsConcs C.kuConcsActs i vk t
  | .norm g => normStep g
  | .disjSplit id picks groups => disjSplitStep U id picks groups
  | .disjFactor id σ ids W μs => disjFactorStep U T id σ ids W μs
  | .disjExpand id k ren => disjExpandStep U id k ren
  | .sameAs s refs => fun Γ => (Step.applyU U T C tbl s Γ).bind (sameAsStep (sigSyms T.sig) refs)
  | .source a => applySource U T tbl a

/-- Certificates: trees of steps. -/
abbrev Cert := CertTree Step Empty

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

/-- **Every step is complete**, with the theory's tables, for every deduction `ND` of the
    attacker. The steps that use a normal-form condition: `forbiddenKD` (ForbiddenKD),
    `kdKuOrder` (`KD` before `KU`), `merge` (unique `KU` and `KD` conclusions), `nonNormal`
    (N1), `pairKU` (`kuCtor`, for the symbols `ND.ctorOnly`), `unionChain` and
    `elemKdKuOrder` (`kuCtor` and `kdBeforeKu`), and, with `elemSplit`, of the theory's own
    conditions (`NDSpec.cond`) that a union destruction gives an element,
    `NDSpec.unionElem`. -/
theorem Step.complete {ND : NDSpec} {T : Theory} {U : Unifier} {tbl : List Source}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig) (htbl : ∀ s ∈ tbl, s.OK FN PN ND T) :
    ∀ (s : Step) (Γ : System) (Γs : List System), s.applyU U T (Tabs.of ND T) tbl Γ = some Γs →
      Complete FN PN ND T Γ Γs
  | .conj _, _, _, h => conjStep_complete h
  | .disj _, _, _, h => disjStep_complete h
  | .ex _ _, _, _, h => exStep_complete hfr h
  | .all _ _ _, _, _, h => allStep_complete hfr h
  | .action _ _ _, _, _, h => actionStep_complete hfr hU rfl h
  | .actionAt _ _ _, _, _, h => actionAtStep_complete hfr hU h
  | .premise _ _ _, _, _, h => premiseStep_complete hfr hU rfl h
  | .kuPremise _ _ _, _, _, h => kuPremiseStep_complete rfl h
  | .eq _ _, _, _, h => eqStep_complete hfr hU h
  | .cyclic _, _, _, h => cyclicStep_complete h
  | .merge _ _ _, _, _, h => mergeStep_complete hfr rfl h
  | .nodeUnify _, _, _, h => nodeUnifyStep_complete hU h
  | .nodeUnifyDefer _ _, _, _, h => nodeUnifyDeferStep_complete hU h
  | .clashIn _ _, _, _, h => clashIn_complete h
  | .clashLin _ _, _, _, h => clashLin_complete h
  | .kdPremise _ _ _ _, _, _, h => kdPremiseStep_complete rfl h
  | .chain _ _ _ _, _, _, h => chainStep_complete hfr hU rfl rfl h
  | .unionChain _ _ _ _ _ _ _, _, _, h => unionChainStep_complete hfr hU rfl rfl rfl h
  | .elemSplit _ _ _, _, _, h => elemSplitStep_complete hfr hU rfl h
  | .elemKdKuOrder _ _ _, _, _, h => elemKdKuOrderStep_complete hfr rfl rfl h
  | .forbiddenKD _ _, _, _, h => forbiddenKDStep_complete h
  | .forbiddenExp _ _ _ _ _, _, _, h => forbiddenExpStep_complete rfl h
  | .forbiddenBP _ _ _ _ _, _, _, h => forbiddenBPStep_complete hfr rfl rfl h
  | .guardEq _ _ _, _, _, h => guardEqStep_complete h
  | .nonNormal _ _ _ _, _, _, h => nonNormalStep_complete h
  | .kdKuOrder _ _ _, _, _, h => kdKuOrderStep_complete hfr rfl h
  | .impossibleChain _ _, _, _, h => impossibleChainStep_complete rfl rfl h
  | .freshOrder _ _ _ _, _, _, h => freshOrderStep_complete hU rfl h
  | .injConst _ _ _ _ _, _, _, h => injConstStep_complete hU rfl rfl h
  | .injOrder _ _ _ _ _, _, _, h => injOrderStep_complete hU rfl rfl h
  | .injMono _ _ _ _ _ _ _ _, _, _, h => injMonoStep_complete rfl rfl hfr h
  | .injNeq _ _ _ _ _ _, _, _, h => injNeqStep_complete hfr rfl rfl h
  | .rename _ _, _, _, h => renameStep_complete h
  | .lessAtom _ _, _, _, h => lessAtomStep_complete h
  | .partSplit _ _ _, _, _, h => partSplitStep_complete hfr h
  | .counter _, _, _, h => counterStep_complete hfr h
  | .forcePart _ _, _, _, h => forcePartStep_complete hfr h
  | .excludeSubterm _ _ _, _, _, h => excludeSubtermStep_complete hfr h
  | .natSplit _ _ _ _, _, _, h => natSplitStep_complete hfr h
  | .neqSplit _ _, _, _, h => neqSplitStep_complete h
  | .negLess _ _, _, _, h => negLessStep_complete h
  | .eval _ _, _, _, h => evalStep_complete hfr hU h
  | .pairKU _ _ _, _, _, h => pairKUStep_complete hfr rfl rfl rfl h
  | .norm _, _, _, h => normStep_complete h
  | .disjSplit _ _ _, _, _, h => disjSplitStep_complete hU h
  | .disjFactor _ _ _ _ _, _, _, h => disjFactorStep_complete hfr hU h
  | .disjExpand _ _ _, _, _, h => disjExpandStep_complete hU h
  | .sameAs s refs, Γ, Γs, h => by
    simp only [Step.applyU] at h
    cases hs : Step.applyU U T (Tabs.of ND T) tbl s Γ with
    | none => rw [hs] at h; cases h
    | some Γs0 =>
      rw [hs] at h
      exact sameAsStep_complete (Step.complete hfr hU htbl s Γ Γs0 hs) h
  | .source _, _, _, h => applySource_complete hfr hU htbl h

/-! ## Without AC and commutative symbols -/

/-- The signatures of `sigCertOk` have no AC and commutative symbols. -/
theorem SigCert.noAxioms {sig : Signature} (h : SigCert sig) : NoAxioms sig :=
  ⟨(sigSyms_free h.multiset h.xor h.dh h.nat h.ac).1, (sigSyms_free h.multiset h.xor h.dh h.nat h.ac).2,
    h.acEquations_eq⟩

variable [DecidableEq FN] [DecidableEq PN]

/-- **The facts about the equational theory, without AC and commutative symbols**: for the
    signatures of `sigCertOk` with confluent equations. -/
theorem EqFacts.of_sigCert {sig : Signature} (hfr : SigCert sig)
    (hconf : Confluent FN PN sig.equations) : EqFacts FN PN sig := by
  have hsc := hfr.hsc
  have hE : sig.equations = sig.rewriteRules := by
    rw [hfr.equations_eq, hfr.rewriteRules_eq]
  have hmod : ∀ m : Msg FN PN, IrreducibleMod sig.acEquations sig.rewriteRules m ↔
      Irreducible sig.equations m := by
    intro m; rw [hfr.acEquations_eq, irreducibleMod_nil, hE]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · intro m hm
    rwa [cn_eq_self hfr.noAxioms.ac hfr.noAxioms.c]
  · intro a b _ _
    rw [hfr.acEquations_eq, ← hE]
    exact uniqueNF_of_confluent hsc hconf a b
  · intro x m hx
    refine ⟨nf sig.equations m, ?_, eqE_nf _ _, (hmod _).2 (nf_irreducible hsc _)⟩
    rw [hfr.equations_eq]
    cases hs : x.sort with
    | msg => rw [hs] at hx; exact hfr.nf_built _ hx
    | fresh =>
      rw [hs] at hx; obtain ⟨n, hn⟩ := hx
      rw [hn, nf_fresh]; exact ⟨n, rfl⟩
    | pub =>
      rw [hs] at hx; obtain ⟨p, hp⟩ := hx
      rw [hp, nf_pub]; exact ⟨p, rfl⟩
    | nat =>
      rw [hs] at hx
      rw [(nf_steps sig.rules m).eq_of_irreducible (hfr.isNat_irreducible hx)]
      exact hx
  · intro θ hθ t ht
    exact (hmod _).2 (Term.inst_irreducible hfr (fun x => (hmod _).1 (hθ x)) t ht)
  · intro θ hθ t ht
    exact declared_inst_built hfr.nat hθ t ht

end Tamarin.Cert
