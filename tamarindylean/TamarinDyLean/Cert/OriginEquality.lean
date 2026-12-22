import TamarinDyLean.Cert.FreshTime
import TamarinDyLean.Cert.GuardedOrigin
import TamarinDyLean.Cert.Antecedent
import TamarinCertCore.NatReplay

/-! Two observations may identify the same object via a common allocation.
Generate candidate actions from local rule fields. A trace invariant must
establish each candidate or the permitted exception, even for observations
that inherit their fields through state. -/
namespace Tamarin.Cert.OriginEquality
open Tamarin.Semantics DY
set_option autoImplicit false

abbrev Action := Fact TheoryTerm

def atTime (g : Formula) (i : TimepointVar) :=
  (Antecedent.actions g).filterMap fun (a,j) => if i == j then some a else none

open ActionInvariant in
def candidates (T : Theory) (as : List Action) (x : TheoryTerm) :=
  (T.rules.flatMap fun r => (rows r as).flatMap fun ts =>
    r.actions.filterMap fun f =>
      let a := render (fun v => fillArg (args as) (slot ts v)) f
      if a.args.contains x then some a else none).eraseDups

def origin (T : Theory) (as : List Action) (a ex : Action) :=
  GuardedOrigin.check T as [] [(false,[a]),(false,[ex])]

def check (T : Theory) (g : Formula) (i j : TimepointVar) (ex : Action) (x y : TheoryTerm) :=
  let lhs := atTime g i
  let rhs := atTime g j
  (candidates T lhs x).any fun a => (candidates T rhs y).any fun b =>
    FreshTime.check T a b && NatReplay.start T [[]] (fun _ => none) [a,b] (.eq x y) &&
      origin T lhs a ex && origin T rhs b ex

variable {T : Theory} {tr : Trace FV PV T.sig.equations} {θ : Valuation FV PV}
  {g : Formula} {i j : TimepointVar} {a ex : Action} {x y : TheoryTerm}
  [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor]

theorem witness (ok : TamarinDyLean.SigOK T.sig)
    (ht : IsTrace T.sig T.protocolAndDeductionRules tr) (hg : Sat T.sig tr θ g)
    (hc : origin T (atTime g i) a ex)
    (no : ¬ ∃ t, tr.actionOccursAt (ex.inst _ θ.msg) t) :
    ∃ t, tr.actionOccursAt (a.inst _ θ.msg) t := by
  have seen : ∀ f ∈ atTime g i, tr.actionOccursAt (f.inst _ θ.msg) (θ.time i) := by
    intro f hf
    simp only [atTime,List.mem_filterMap] at hf
    obtain ⟨⟨b,k⟩,hb,he⟩ := hf
    split at he <;> try contradiction
    rename_i eq
    cases beq_iff_eq.mp eq
    cases he
    exact Antecedent.occurs hg hb
  obtain ⟨q,hq,t,_,_,acts⟩ := GuardedOrigin.sound ok ht hc seen (by simp)
  simp only [ActionInvariant.transform,List.map_cons,List.map_nil,List.mem_cons,
    List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨t,acts _ (by simp)⟩
  · exact (no ⟨t,acts _ (by simp)⟩).elim

theorem sound (ok : TamarinDyLean.SigOK T.sig) (hn : T.sig.nat = true)
    (ht : IsTrace T.sig T.protocolAndDeductionRules tr) (hg : Sat T.sig tr θ g)
    (hc : check T g i j ex x y) (no : ¬ ∃ t, tr.actionOccursAt (ex.inst _ θ.msg) t) :
    (x.inst θ.msg).cls T.sig.equations = (y.inst θ.msg).cls _ := by
  simp only [check,List.any_eq_true,Bool.and_eq_true] at hc
  obtain ⟨p,_,q,_,⟨⟨fresh,h⟩,hp⟩,hq⟩ := hc
  obtain ⟨t,ha⟩ := witness ok ht hg hp no
  obtain ⟨u,hb⟩ := witness ok ht hg hq no
  have same := FreshTime.sound ok hn ht fresh ha hb
  subst u
  apply Msg.cls_eq_iff.mpr
  exact NatReplay.start_sound ok.natsyms ht (θ := θ) (u := t) h
    (by intro f hf; simp at hf; rcases hf with rfl | rfl <;> assumption)
    (by intro k v hv; contradiction)

end Tamarin.Cert.OriginEquality
