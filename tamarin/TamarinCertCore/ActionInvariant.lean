import TamarinCertCore.Invariant
import TamarinShared.ProtocolProofs.ExecutionInvariant
import TamarinCertCore.OriginReduction

/-! Check joint origins of actions by induction over rule firings. Each
alternative describes actions at a common time. A rule either witnesses a
non-strict alternative directly or inherits a witness from an earlier
producer. Inferred state predicates are checked against every producer. -/
namespace Tamarin.Cert.ActionInvariant
open Tamarin.Semantics
set_option autoImplicit false

/-- A disjunction of conjunctions. The flag requires a strictly earlier witness. -/
abbrev Goals (α : Type) := List (Bool × List (Fact α))
abbrev Slot := Term Empty String Nat

def transform {α β : Type} (f : Fact α → Fact β) (goals : Goals α) : Goals β :=
  goals.map fun (strict, fs) => (strict, fs.map f)

def render {α β : Type} (v : α → β) (f : Fact α) : Fact β :=
  ⟨f.name, f.persistent, f.args.map v⟩

/-- Prefer copying a whole argument. Otherwise try constructing it from
smaller ones. Missing variables can lead to bad suggestions, which must
pass the same reconstruction and preservation checks as every other guess. -/
def slot (xs : List TheoryTerm) : TheoryTerm → Slot
  | .fresh e => e.elim
  | .pub s => .pub s
  | .var x => .var (xs.idxOf (.var x))
  | .app f ts => if ts.isEmpty then .app f [] else
      match xs.idxOf? (.app f ts) with
      | some i => .var i
      | none => .app f (ts.map (slot xs))

def project (xs : List TheoryTerm) := transform (render (slot xs))

def fillArg (xs : List TheoryTerm) : Slot → TheoryTerm
  | .fresh e => e.elim
  | .pub s => .pub s
  | .var i => xs[i]?.getD (.pub "")
  | .app f ts => .app f (ts.map (fillArg xs))

def fill (xs : List TheoryTerm) := transform (render (fillArg xs))

variable {E : List Equation} {F P : Type} [PubConst P]

noncomputable def groundArg (xs : List (MsgE F P E)) : Slot → MsgE F P E
  | .fresh e => e.elim
  | .pub s => Msg.cls E (.pub (PubConst.const s))
  | .var i => xs[i]?.getD (Msg.cls E (.pub (PubConst.const "")))
  | .app f ts => MsgE.applySym f (ts.map (groundArg xs))

noncomputable def ground (xs : List (MsgE F P E)) := transform (render (groundArg xs))

theorem fillArg_inst (xs : List TheoryTerm) (σ : GSubst F P) (s : Slot) :
    ((fillArg xs s).inst σ).cls E = groundArg (xs.map fun t => (t.inst σ).cls E) s := by
  induction s using Term.rec (motive_2 := fun ss =>
    ss.map (fun s => ((fillArg xs s).inst σ).cls E) =
    ss.map (groundArg (xs.map fun t => (t.inst σ).cls E))) with
  | fresh e => exact e.elim
  | pub => rw [fillArg, groundArg]; rfl
  | var i => simp only [fillArg, groundArg, List.getElem?_map]; cases xs[i]? <;> rfl
  | app f ts ih => simp only [fillArg, Term.inst_app, Msg.cls_app, groundArg, List.map_map, Function.comp_def, ih]
  | nil => rfl
  | cons _ _ ih jh => simp only [List.map_cons, ih, jh]

theorem fill_inst (p : Goals Slot) (xs : List TheoryTerm) (σ : GSubst F P) :
    transform (Fact.inst E σ) (fill xs p) = ground (xs.map fun t => (t.inst σ).cls E) p := by
  simp only [fill, ground, render, transform, List.map_map, Function.comp_def, Fact.inst, fillArg_inst]
  rfl

structure State where
  name : String
  pattern : Goals Slot

/-- At an observation a strict alternative cannot be witnessed locally.
For a state producer, even its own actions precede the consumer, so
strictness can be relaxed for that step. -/
def supported {α : Type} [DecidableEq α] (v : TheoryTerm → α) (states : List State)
    (r : Rule) (goals : Goals TheoryTerm) (enforce : Bool) :=
  let fs := transform (render v) goals
  let actions := r.actions.map (render v)
  fs.any (fun (strict,gs) => !(strict && enforce) &&
    gs.all (actions.contains ·)) ||
  r.premises.any fun f => states.any fun s => f.name == s.name &&
    (transform (render v) (fill f.args s.pattern)).all (fs.contains ·)

/-- Try direct comparison before analyzing the possible producers of one
premise. Each producer may give a different witness. -/
def produces (T : Theory) (excluded : Goals TheoryTerm → Bool)
    (states : List State) (r : Rule) (goals : Goals TheoryTerm) (enforce : Bool) :=
  excluded goals || supported id states r goals enforce ||
    r.premises.any fun f => (T.producers f.name).all fun (_,out) =>
      let E := T.sig.equations
      supported (OriginReduction.eval E (OriginReduction.env E f.args out.args)) states r goals enforce

def preserves (T : Theory) (excluded : Goals TheoryTerm → Bool) (states : List State) (s : State) (r : Rule) :=
  r.conclusions.all fun f =>
    f.name != s.name || produces T excluded states r (fill f.args s.pattern) false

def vals (T : Theory) (σ : GSubst F P) (xs : List TheoryTerm) :=
  xs.map fun t => (t.inst σ).cls T.sig.equations

def rows (r : Semantics.Rule) : List (Fact TheoryTerm) → List (List TheoryTerm)
  | [] => [[]]
  | a :: as => r.actions.flatMap fun b =>
      if a.name == b.name then (rows r as).map (b.args ++ ·) else []

def args (as : List (Fact TheoryTerm)) := as.flatMap (·.args)

theorem rows_complete {T : Theory} {tr : Trace F P T.sig.equations} {u : Rat} {r : Rule}
    {σ θ : GSubst F P} (fire : FiringAt T tr u r σ) {as : List (Fact TheoryTerm)}
    (hg : ∀ a ∈ as, tr.actionOccursAt (a.inst T.sig.equations θ) u) :
    ∃ ys ∈ rows r as, vals T θ (args as) = vals T σ ys := by
  induction as with
  | nil => exact ⟨[],by simp [rows],rfl⟩
  | cons a as ih =>
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp (fire.actionsAt (hg a (by simp)))
    obtain ⟨ys,hy,he⟩ := ih fun c hc => hg c (List.mem_cons_of_mem a hc)
    have hn : a.name = b.name := congrArg (fun f : GFact F P T.sig.equations => f.name) eq.symm
    refine ⟨b.args ++ ys,List.mem_flatMap.mpr ⟨b,hb,?_⟩,?_⟩
    · simp only [hn, beq_self_eq_true, ↓reduceIte]
      exact List.mem_map_of_mem hy
    have ha : vals T θ a.args = vals T σ b.args := congrArg Semantics.Fact.args eq.symm
    simp only [args, vals, List.flatMap_cons, List.map_append] at *
    rw [ha,he]

/-- Carry just those alternatives that can be expressed in terms of a
premise. Prune the candidates until they are jointly inductive. -/
def candidates (T : Theory) (as : List (Fact TheoryTerm)) (p : Goals Slot) : List State :=
  T.rules.flatMap fun r => (rows r as).flatMap fun xs =>
    let goals := fill xs p
    r.premises.filterMap fun f =>
      let pat := (project f.args goals).filter fun q =>
        (fill f.args [q]).all (goals.contains ·)
      if pat.isEmpty then none else some ⟨f.name, pat⟩

def joint (T : Theory) (as : List (Fact TheoryTerm)) (fs : Goals TheoryTerm)
    (excluded : Goals TheoryTerm → Bool) : Bool :=
  let p := project (args as) fs
  let guesses := candidates T as p
  let ss := pruneInvariant guesses fun ss s =>
    (T.protocolAndDeductionRules ++ [freshRule]).all (preserves T excluded ss s)
  !as.isEmpty && fill (args as) p == fs &&
    (T.protocolAndDeductionRules ++ [freshRule]).all fun r =>
      ss.all (fun s => preserves T excluded ss s r) && (rows r as).all fun xs => produces T excluded ss r (fill xs p) true

def Seen (tr : Trace F P E) (goals : Goals (MsgE F P E)) (t : Rat) (enforce : Bool) :=
  ∃ q ∈ goals, ∃ u, u ≤ t ∧ (q.1 && enforce → u < t) ∧ ∀ f ∈ q.2, tr.actionOccursAt f u

/-- A producer only needs to establish the invariant when all the projected
alternatives can belong to the goal at the original observation. -/
def Inv (tr : Trace F P E) (target : Goals (MsgE F P E)) (ss : List State) (i : Nat) (f : GFact F P E) :=
  ∀ s ∈ ss, f.name = s.name → ground f.args s.pattern ⊆ target → ∃ j < i, Seen tr (ground f.args s.pattern) ↑(j+1) false

variable {T : Theory} {tr : Trace F P T.sig.equations} {ss : List State} {r : Rule}
  {σ : GSubst F P} {i : Nat} {t : Rat}
  {excluded : Goals TheoryTerm → Bool} {target : Goals (MsgE F P T.sig.equations)}

def Excludes (E : List Equation) (excluded : Goals TheoryTerm → Bool)
    (target : Goals (MsgE F P E)) :=
  ∀ (σ : GSubst F P) (fs : Goals TheoryTerm), excluded fs → ¬ transform (Fact.inst E σ) fs ⊆ target

theorem supported_sound {α : Type} [DecidableEq α]
    {v : TheoryTerm → α} {ρ : α → MsgE F P T.sig.equations}
    (hv : ∀ x, ρ (v x) = (x.inst σ).cls T.sig.equations)
    (fire : FiringAt T tr ↑(i+1) r σ)
    (pre : ∀ f ∈ r.premises, Inv tr target ss i (f.inst _ σ)) {fs : Goals TheoryTerm} {enforce : Bool}
    (h : supported v ss r fs enforce) (subgoal : transform (Fact.inst _ σ) fs ⊆ target) :
    Seen tr (transform (Fact.inst _ σ) fs) ↑(i+1) enforce := by
  have inst : ∀ a, render ρ (render v a) = a.inst T.sig.equations σ := by
    intro a
    simp [render, Fact.inst, Function.comp_def, hv]
  have comp (gs : Goals TheoryTerm) :
      transform (render ρ) (transform (render v) gs) = transform (Fact.inst _ σ) gs := by
    simp only [transform,List.map_map,Function.comp_def,inst]
  simp only [supported, Bool.or_eq_true, List.all_eq_true, List.contains_iff_mem,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rw [← comp] at subgoal ⊢
  rcases h with ⟨⟨strict,gs⟩,hm,allow,direct⟩ | ⟨f,hf,s,hs,hn,sub⟩
  · refine ⟨_,List.mem_map_of_mem hm,_,Rat.le_refl,?_,?_⟩
    · simp at allow; grind
    intro g hg
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (direct x hx)
    rw [inst]
    exact fire.action a ha
  have sub' : ground (f.inst T.sig.equations σ).args s.pattern ⊆ target := by
    change ground (f.args.map fun t => (t.inst σ).cls _) s.pattern ⊆ target
    rw [← fill_inst,← comp]
    intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact subgoal (List.mem_map_of_mem (sub _ hw))
  obtain ⟨j,hj,prior⟩ := pre f hf s hs hn sub'
  change Seen tr (ground (f.args.map fun t => (t.inst σ).cls T.sig.equations) s.pattern) _ _ at prior
  rw [← fill_inst,← comp] at prior
  obtain ⟨q,hq,u,le,_,act⟩ := prior
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
  have hji : ((j+1 : Nat) : Rat) < ↑(i+1) := by exact_mod_cast Nat.succ_lt_succ hj
  have lt : u < ↑(i+1) := by grind
  exact ⟨_,List.mem_map_of_mem (sub x hx),u,Rat.le_of_lt lt,fun _ => lt,act⟩

theorem seen (ok : Excludes T.sig.equations excluded target) {ex : Execution F P T.sig.equations}
    (hv : ex.Valid T.sig T.protocolAndDeductionRules)
    (fire : Execution.Fired T ex i r σ)
    (pre : ∀ f ∈ r.premises, Inv ex.trace target ss i (f.inst _ σ)) {fs : Goals TheoryTerm} {enforce : Bool}
    (h : produces T excluded ss r fs enforce) (subgoal : transform (Fact.inst _ σ) fs ⊆ target) :
    Seen ex.trace (transform (Fact.inst _ σ) fs) ↑(i+1) enforce := by
  simp only [produces, Bool.or_eq_true, List.any_eq_true, List.all_eq_true] at h
  rcases h with (impossible | direct) | ⟨f,hf,h⟩
  · exact False.elim (ok σ fs impossible subgoal)
  · exact supported_sound (ρ := fun x => (x.inst σ).cls _) (fun _ => rfl) (fire.firingAt hv) pre direct subgoal
  obtain ⟨⟨_,out⟩,hr,τ,_,_,_,eq⟩ := fire.origin hv f hf
  exact supported_sound (ρ := fun t => (OriginReduction.realize σ τ t).cls _)
    (OriginReduction.eval_ok (OriginReduction.env_ok (xs := f.args) (ys := out.args)
      (congrArg Fact.args eq.symm))) (fire.firingAt hv) pre (h _ hr) subgoal

theorem premises (ok : Excludes T.sig.equations excluded target) {ex : Execution F P T.sig.equations}
    (hv : ex.Valid T.sig T.protocolAndDeductionRules)
    (hc : ∀ r ∈ T.protocolAndDeductionRules ++ [freshRule], ∀ s ∈ ss, preserves T excluded ss s r)
    (fire : Execution.Fired T ex i r σ) :
    ∀ f ∈ r.premises, Inv ex.trace target ss i (f.inst _ σ) := by
  induction i using Nat.strongRecOn generalizing r σ with
  | ind i ih =>
    intro f hf s hs name sub
    obtain ⟨⟨r',x⟩,hr,τ,j,hj,prior,eq⟩ := fire.origin hv f hf
    simp only [Theory.producers, List.mem_flatMap, List.mem_map, List.mem_filter,
      Prod.mk.injEq, beq_iff_eq] at hr
    obtain ⟨rule,hr,y,⟨hy,hn⟩,rfl,rfl⟩ := hr
    have h := List.all_eq_true.mp (hc rule hr s hs) y hy
    change f.name = s.name at name
    simp only [hn, name, bne_self_eq_false, Bool.false_or] at h
    have result := seen ok hv prior (ih j hj prior) h
    rw [fill_inst] at result
    rw [← eq] at sub ⊢
    exact ⟨j,hj,result sub⟩

theorem joint_sound (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    {as : List (Fact TheoryTerm)} {fs : Goals TheoryTerm} {θ : GSubst F P}
    (ok : Excludes T.sig.equations excluded (transform (Fact.inst _ θ) fs))
    (hc : joint T as fs excluded)
    (hg : ∀ a ∈ as, tr.actionOccursAt (a.inst _ θ) t) :
    Seen tr (transform (Fact.inst _ θ) fs) t true := by
  obtain ⟨ex,hv,rfl⟩ := ht
  simp only [joint, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨pos,back⟩,hc⟩ := hc
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil as (show as ≠ [] by simpa using pos)
  obtain ⟨⟨r,x⟩,hr,σ,i,fire,rfl,_⟩ := Execution.fired_of_action (T := T) hv (hg a ha)
  simp only [Theory.emitters, List.mem_flatMap, List.mem_map, List.mem_filter,
    Prod.mk.injEq, beq_iff_eq] at hr
  obtain ⟨r',hr,_,_,rfl,rfl⟩ := hr
  obtain ⟨ys,hy,eq⟩ := rows_complete (fire.firingAt hv) hg
  have pre := premises ok hv (fun r hr => (hc r hr).1) fire
  have result := seen ok hv fire pre ((hc r' hr).2 _ hy)
  unfold vals at eq
  rw [fill_inst, ← eq, ← fill_inst, back] at result
  exact result (fun _ h => h)

end Tamarin.Cert.ActionInvariant
