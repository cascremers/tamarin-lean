import TamarinShared.ProtocolProofs.FreshObservation

namespace Tamarin.Semantics.Exposure.ProjectionFlow

/-- Identify the variable and projection whose bit supplies this result. -/
def sourceAt : Expr → List Bool → Option (Var × List Bool)
  | .var v, path => some (v,path)
  | .pair a _, false :: path => sourceAt a path
  | .pair _ b, true :: path => sourceAt b path
  | .project b a, path => sourceAt a (b :: path)
  | _, _ => none

theorem sourceAt_sound {a : Expr} {path : List Bool} {v p}
    (h : sourceAt a path = some (v,p)) (env : Var → Bits) : a.eval env path = env v p := by
  induction a generalizing path with
  | var x => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl
  | pair a b ha hb =>
    cases path with
    | nil => contradiction
    | cons d ds => cases d <;> first | exact ha h | exact hb h
  | project d a ih => exact ih h
  | zero | add | join => contradiction

abbrev Paths := List (String × List (Nat × List Bool))

def fields {α : Type} (cols : Paths) (f : Fact α) : List (α × List Bool) :=
  ((cols.lookup f.name).getD []).filterMap fun (j,path) => f.args[j]?.map (·,path)

theorem fields_inst {E : List Equation} (cols : Paths) (p : Fact TheoryTerm) (σ : GSubst FV PV) :
    fields cols (p.inst E σ) = (fields cols p).map (fun (t,path) => ((t.inst σ).cls E,path)) := by
  simp [fields,Fact.inst,List.map_filterMap,List.getElem?_map,Function.comp_def,Option.map_map]

def sources (ops : Operations) (cols : Paths) (r : Rule) :=
  (r.premises.flatMap (fields cols)).filterMap (fun (t,path) => sourceAt (encode ops t) path)

def checkMarks (ops : Operations) (cols : Paths) (name : String) (r : Rule) :=
  (r.conclusions ++ r.actions).all (fun f => (fields cols f).all (fun (t,path) =>
    (sourceAt (encode ops t) path).any fun (v,p) =>
      (v.sort == .fresh && r.actions.contains ⟨name,false,[.var v]⟩) || (sources ops cols r).contains (v,p)))

def Marked {E : List Equation} {ops : Operations} {atoms} (ok : (algebra ops atoms).Respects E) (cols : Paths) (f : GFact FV PV E) :=
  ∀ x ∈ fields cols f, (algebra ops atoms).onClass ok x.1 x.2 = true

theorem preservesMarks {T : Theory} {tr : Trace FV PV T.sig.equations} {time r σ}
    (fire : FiringAt T tr time r σ) (ops : Operations) (name : String)
    (ok : (algebra ops (namedAtoms tr name)).Respects T.sig.equations) (cols : Paths)
    (checked : checkMarks ops cols name r = true)
    (pre : ∀ p ∈ r.premises, Marked ok cols (p.inst _ σ))
    (p : Fact TheoryTerm) (hp : p ∈ r.conclusions ++ r.actions) : Marked ok cols (p.inst _ σ) := by
  let env := environment ops (namedAtoms tr name) σ
  intro x hx
  rw [fields_inst] at hx
  obtain ⟨⟨t,path⟩,ht,rfl⟩ := List.mem_map.mp hx
  have yes := List.all_eq_true.mp (List.all_eq_true.mp checked p hp) (t,path) ht
  change (sourceAt (encode ops t) path).any _ = true at yes
  cases h : sourceAt (encode ops t) path with
  | none => simp [h] at yes
  | some vp =>
    obtain ⟨v,q⟩ := vp
    simp only [h,Option.any_some,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at yes
    change (algebra ops (namedAtoms tr name)).eval (t.inst σ) path = true
    rw [← sound,sourceAt_sound h]
    rcases yes with ⟨sort,has⟩ | carried
    · exact markedFresh fire ops name v sort has q
    · obtain ⟨⟨b,pp⟩,hb,matched⟩ := List.mem_filterMap.mp carried
      obtain ⟨prem,hp,selected⟩ := List.mem_flatMap.mp hb
      have g := List.mem_map_of_mem (f := fun (t,path) => ((t.inst σ).cls T.sig.equations,path)) selected
      rw [← fields_inst] at g
      have good := pre prem hp _ g
      change (algebra ops (namedAtoms tr name)).eval (b.inst σ) pp = true at good
      rw [← sound,sourceAt_sound matched] at good
      exact good

end Tamarin.Semantics.Exposure.ProjectionFlow
