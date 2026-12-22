import TamarinShared.ProtocolProofs.QuotientApplication
import TamarinShared.ProtocolProofs.SharedExponent
import TamarinShared.ProtocolProofs.ActionOrigin
import TamarinDyLean.Cert.Antecedent

/-! A field equality can follow from cancellation. For a fixed public
base g, compare observations (g^a, p, p^a) and (g^b, p, p^b). A third
observation must establish that p itself is a power of g. -/
namespace Tamarin.Cert.SharedPower
open Tamarin.Semantics TamarinDyLean
set_option autoImplicit false

abbrev Action := Fact TheoryTerm

def fields (a e : Action) (k : TheoryTerm) :=
  a.args.zipIdx.filterMap fun (v,i) => if v == k then e.args[i]? else none

def powers (a e : Action) (k : TheoryTerm) :=
  (fields a e k).filterMap fun
    | .app "exp" [.pub g,x] => some (g,x)
    | _ => none

def bases (T : Theory) (a : Action) (k : TheoryTerm) :=
  (T.actionPatterns a.name).head?.toList.flatMap fun e => (powers a e k).map Prod.fst

def column (T : Theory) (a : Action) (k : TheoryTerm) (g : String) :=
  (T.actionPatterns a.name).all fun e => (powers a e k).any fun z => z.1 == g

def row (T : Theory) (a : Action) (x k d : TheoryTerm) (g : String) :=
  (T.actionPatterns a.name).all fun e => (powers a e x).any fun z =>
    z.1 == g && (fields a e k).any fun p => (fields a e d).contains (.app "exp" [p,z.2])

def check (T : Theory) (guard : Formula) : Formula → Bool
  | .eq x y =>
    let acts := Antecedent.actions guard
    dhEquations.all T.sig.equations.contains &&
    acts.any fun (w,_) => w.args.any fun k => (bases T w k).any fun g =>
      column T w k g && acts.any fun (a,_) => a.args.any fun d =>
        row T a x k d g && acts.any fun (b,_) => row T b y k d g
  | _ => false

variable {T : Theory} {tr : Trace FV PV T.sig.equations} {θ σ : GSubst FV PV}
  {a e : Action} {k d x v : TheoryTerm} {t : Rat} {g : String}

private abbrev M := Msg FV PV
private abbrev pow (x y : M) : M := .app "exp" [x,y]
private abbrev gen (g : String) : M := .pub (PubConst.const g)

theorem field_eq {E : List Equation} (he : e.inst E σ = a.inst E θ) (h : v ∈ fields a e k) :
    (k.inst θ).cls E = (v.inst σ).cls E := by
  simp only [fields,List.mem_filterMap] at h
  obtain ⟨⟨u,i⟩,hi,h⟩ := h
  split at h <;> try contradiction
  rename_i eq
  have hu := List.mem_zipIdx_iff_getElem?.mp hi
  simp only [beq_iff_eq] at eq
  subst u
  simpa [Fact.inst,hu,h] using congrArg (fun f => f.args[i]?) he.symm

theorem of_power (h : (g,v) ∈ powers a e k) :
    Term.app "exp" [.pub g,v] ∈ fields a e k := by
  obtain ⟨t,ht,eq⟩ := List.mem_filterMap.mp h
  split at eq <;> try contradiction
  cases eq
  exact ht

theorem column_sound (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    (ha : tr.actionOccursAt (a.inst _ θ) t) (h : column T a k g) :
    ∃ z, (k.inst θ).cls T.sig.equations = (pow (gen g) z).cls _ := by
  obtain ⟨e,he,σ,_,eq⟩ := T.action_origin ht ha
  obtain ⟨⟨_,v⟩,hv,hg⟩ := List.any_eq_true.mp (List.all_eq_true.mp h e he)
  cases beq_iff_eq.mp hg
  exact ⟨v.inst σ,field_eq eq (of_power hv)⟩

theorem row_sound (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    (ha : tr.actionOccursAt (a.inst _ θ) t) (h : row T a x k d g)
    {p : M} (hp : (k.inst θ).cls T.sig.equations = p.cls _) :
    ∃ z, (x.inst θ).cls T.sig.equations = (pow (gen g) z).cls _ ∧
      (d.inst θ).cls T.sig.equations = (pow p z).cls _ := by
  obtain ⟨e,he,σ,_,eq⟩ := T.action_origin ht ha
  have hit := List.all_eq_true.mp h e he
  simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hit
  obtain ⟨⟨_,v⟩,hv,rfl,u,hu,hd⟩ := hit
  refine ⟨v.inst σ,field_eq eq (of_power hv), (field_eq eq hd).trans ?_⟩
  have same := (field_eq eq hu).symm.trans hp
  change (pow (u.inst σ) (v.inst σ)).cls _ = _
  simp only [pow,Msg.cls_app,List.map_cons,List.map_nil,same]

theorem sound (ht : IsTrace T.sig T.protocolAndDeductionRules tr) {φ ψ : Formula}
    {ρ : Valuation FV PV} (hc : check T φ ψ) (h : Sat T.sig tr ρ φ) : Sat T.sig tr ρ ψ := by
  unfold check at hc
  split at hc <;> try contradiction
  simp only [List.any_eq_true,Bool.and_eq_true] at hc
  obtain ⟨dh,⟨w,i⟩,hw,k,_,g,_,col,⟨a,j⟩,ha,d,_,ra,⟨b,l⟩,hb,rb⟩ := hc
  obtain ⟨z,hz⟩ := column_sound ht (Antecedent.occurs h hw) col
  obtain ⟨u,hu,eu⟩ := row_sound ht (Antecedent.occurs h ha) ra hz
  obtain ⟨v,hv,ev⟩ := row_sound ht (Antecedent.occurs h hb) rb hz
  exact Msg.cls_eq_iff.mp (hu.trans ((cancel_shared_exponent dh (gen g) z u v
    (eu.symm.trans ev)).trans hv.symm))

end Tamarin.Cert.SharedPower
