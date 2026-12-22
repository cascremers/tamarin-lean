import TamarinDyLean.Cert.OriginEquality
import TamarinDyLean.Cert.BoundedOrigin
import TamarinShared.ProtocolProofs.LinearOrigin
import TamarinDyLean.Cert.SubtermInvariant
import TamarinDyLean.Cert.Antecedent

/-! Monotonicity and uniqueness for observations of a linear state.
The key names one token history. Observations must write the observed
value, and every step must preserve it or increase it in a checked transitive order.
Strict growth at each observation also gives injectivity in time. -/
namespace Tamarin.Cert.LinearGrowth
open Tamarin.Semantics TamarinDyLean DY IndexedBudget LinearHistory FieldPair ApplicationOrder
set_option autoImplicit false

abbrev Slot := String × Nat
def index (s : Columns) : Fields := [(s.name,s.left)]

structure Watch where
  key : Slot
  val : Slot
  strict : Bool
  less : Signature → TheoryTerm → TheoryTerm → Bool

def step (sig : Signature) (w : Watch) (s : Columns) (r : Semantics.Rule) :=
  let writes := r.conclusions.filterMap (read s)
  let inputs := r.premises.filterMap (read s)
  (inputs.all fun (k,x) => writes.any fun (l,y) =>
    k == l && (x == y || w.less sig x y)) &&
  (r.actions.filterMap (field [w.key])).all fun k =>
    (r.actions.filterMap (field [w.val])).all fun y =>
      writes.contains (k,y) &&
      inputs.all fun (_,x) => (!w.strict && x == y) || w.less sig x y

def valid (T : Theory) (w : Watch) (s : Columns) :=
  T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) &&
  (T.protocolAndDeductionRules ++ [freshRule]).all (balanced (index s) []) &&
  (T.protocolAndDeductionRules ++ [freshRule]).all (step T.sig w s)

variable {T : Theory} {s : Columns} {w : Watch}
abbrev M' (T : Theory) := MsgE FV PV T.sig.equations
abbrev Fact' (T : Theory) := GFact FV PV T.sig.equations

def Has (s : Columns) (k y : M' T) (fs : List (Fact' T)) :=
  ∃ f ∈ fs, read s f = some (k,y)

def Noted (col : Slot) (xs : List (Fact' T)) (x : M' T) :=
  ∃ a ∈ xs, field [col] a = some x

private theorem recover {σ : GSubst FV PV} {col : Slot} {fs : List (Fact TheoryTerm)}
    {x : M' T} (h : Noted (T := T) col (fs.map (Fact.inst _ σ)) x) :
    ∃ t ∈ fs.filterMap (field [col]), (t.inst σ).cls T.sig.equations = x := by
  obtain ⟨a,ha,eq⟩ := h
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
  have inst : field [col] (f.inst T.sig.equations σ) =
      (field [col] f).map (fun t => (t.inst σ).cls T.sig.equations) := by
    unfold field
    cases hh : [col].lookup f.name <;> simp [Fact.inst,hh,List.getElem?_map]
  rw [inst, Option.map_eq_some_iff] at eq
  obtain ⟨t,ht,rfl⟩ := eq
  exact ⟨_,List.mem_filterMap.mpr ⟨_,hf,ht⟩,rfl⟩

private theorem written {r : Semantics.Rule} {x y : TheoryTerm} {σ : GSubst FV PV}
    (h : (x,y) ∈ r.conclusions.filterMap (read s)) :
    Has (T := T) s ((x.inst σ).cls _) ((y.inst σ).cls _)
      (outputs (hit (index s) ((x.inst σ).cls _)) (r.inst _ σ)) := by
  obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp h
  have hr : read s (c.inst T.sig.equations σ) = some ((x.inst σ).cls _, (y.inst σ).cls _) := by
    rw [read_inst, he]; rfl
  refine ⟨_,List.mem_filter.mpr ⟨List.mem_map_of_mem hc,?_⟩,hr⟩
  unfold FieldPair.read at hr
  split at hr <;> try contradiction
  rename_i hn
  cases h : (c.inst T.sig.equations σ).args[s.left]? <;>
    cases e : (c.inst T.sig.equations σ).args[s.right]? <;> simp [h,e] at hr
  simp [hit,index,field,beq_iff_eq.mp hn,h,hr.1]

/-- The order is checked on rule syntax but must hold on the actual
instantiated arguments modulo the signature's equations. -/
structure OrderSpec (T : Theory) (cmp : Signature → TheoryTerm → TheoryTerm → Bool)
    (R : M' T → M' T → Prop) : Prop where
  trans : ∀ {x y z}, R x y → R y z → R x z
  valid : ∀ {σ : GSubst FV PV} {x y}, σ.RespectsSorts T.sig → cmp T.sig x y →
    R ((x.inst σ).cls _) ((y.inst σ).cls _)

def Grows {α : Type} (R : α → α → Prop) (strict : Bool) (x y : α) :=
  R x y ∨ (strict = false ∧ x = y)

variable {R : M' T → M' T → Prop}

private theorem compose {x y z : M' T} {b : Bool} (spec : OrderSpec T w.less R)
    (h : Grows R false x y) (g : Grows R b y z) : Grows R b x z := by
  rcases h with lt | ⟨_,rfl⟩
  · rcases g with lt' | ⟨_,rfl⟩
    · exact .inl (spec.trans lt lt')
    · exact .inl lt
  · exact g

variable {r : Semantics.Rule} {k y : M' T} {σ : GSubst FV PV}

private theorem advance (spec : OrderSpec T w.less R) (hs : σ.RespectsSorts T.sig)
    (hc : step T.sig w s r)
    {x : M' T} (hin : Has (T := T) s k x (inputs (hit (index s) k) (r.inst _ σ))) :
    ∃ z, Has (T := T) s k z (outputs (hit (index s) k) (r.inst _ σ)) ∧
      Grows R false x z := by
  obtain ⟨f,hf,he⟩ := hin
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_filter.mp hf).1).1
  rw [read_inst] at he
  obtain ⟨⟨a,b⟩,hab,eq⟩ := Option.map_eq_some_iff.mp he
  cases eq
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).1 (a,b)
    (List.mem_filterMap.mpr ⟨p,hp,hab⟩)
  simp only [List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨_,z⟩,hz,rfl,move⟩ := h
  refine ⟨_,written hz,?_⟩
  rcases move with rfl | lt
  · exact .inr ⟨rfl,rfl⟩
  · exact .inl (spec.valid hs lt)

private theorem observe (spec : OrderSpec T w.less R) (hs : σ.RespectsSorts T.sig)
    (hc : step T.sig w s r)
    (hk : Noted (T := T) w.key (r.inst _ σ).actions k)
    (hy : Noted (T := T) w.val (r.inst _ σ).actions y) :
    Has (T := T) s k y (outputs (hit (index s) k) (r.inst _ σ)) ∧
    ∀ x, Has (T := T) s k x (inputs (hit (index s) k) (r.inst _ σ)) →
      Grows R w.strict x y := by
  obtain ⟨a,ha,rfl⟩ := recover hk
  obtain ⟨b,hb,rfl⟩ := recover hy
  have q := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 a ha) b hb
  obtain ⟨write,prev⟩ := Bool.and_eq_true_iff.mp q
  refine ⟨written (List.contains_iff_mem.mp write),?_⟩
  rintro x ⟨f,hf,he⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_filter.mp hf).1).1
  rw [read_inst] at he
  obtain ⟨⟨u,v⟩,huv,eq⟩ := Option.map_eq_some_iff.mp he
  have h := List.all_eq_true.mp prev (u,v) (List.mem_filterMap.mpr ⟨p,hp,huv⟩)
  rw [← (Prod.mk.inj eq).2]
  simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at h
  rcases h with ⟨rel,rfl⟩ | lt
  · exact .inr ⟨rel,rfl⟩
  · exact .inl (spec.valid hs lt)

def Seen (tr : Trace FV PV T.sig.equations) (col : Slot) (x : M' T) (t : Rat) :=
  ∃ a, tr.actionOccursAt a t ∧ field [col] a = some x

private theorem at_step {ex : Execution FV PV T.sig.equations} {col : Slot} {i : Nat}
    (hi : i < ex.seq.length) (h : Seen (T := T) ex.trace col k ((i+1 : Nat) : Rat)) :
    Noted (T := T) col ex.seq[i].1.actions k := by
  obtain ⟨a,⟨n,he,_,ha⟩,hk⟩ := h
  have eq : i+1 = n := by exact_mod_cast he
  subst n
  exact ⟨a,(traceOf_at ex.seq (Nat.succ_pos i) hi a).mp ha,hk⟩

theorem ordered (spec : OrderSpec T w.less R) {tr : Trace FV PV T.sig.equations}
    (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    (hc : valid T w s) {x : M' T} {t u : Rat}
    (key₁ : Seen (T := T) tr w.key k t) (val₁ : Seen (T := T) tr w.val x t)
    (key₂ : Seen (T := T) tr w.key k u) (val₂ : Seen (T := T) tr w.val y u)
    (lt : t < u) : Grows R w.strict x y := by
  classical
  obtain ⟨ex,hv,rfl⟩ := ht
  obtain ⟨_,⟨_ | i,rfl,⟨pos,hi⟩,_⟩,_⟩ := id key₁
  · omega
  obtain ⟨_,⟨_ | j,rfl,⟨pos',hj⟩,_⟩,_⟩ := id key₂
  · omega
  have hi : i < ex.seq.length := by simpa [Execution.trace,traceOf_length,Nat.lt_iff_add_one_le] using hi
  have hj : j < ex.seq.length := by simpa [Execution.trace,traceOf_length,Nat.lt_iff_add_one_le] using hj
  have ij : i+1 < j+1 := by exact_mod_cast lt
  let pick := hit (index s) k
  simp only [valid,Bool.and_eq_true] at hc
  obtain ⟨⟨clean,bal⟩,steps⟩ := hc
  obtain ⟨hist,_,links⟩ := LinearHistory.ofExecution hv k pick clean (by
    intro n q θ current hs
    have budget := IndexedBudget.balance (index s) [] bal k (q.inst _ θ) ⟨q,hs,θ,current.sorted,rfl⟩
    simp only [outputs,inputs,← List.countP_eq_length_filter,pick]
    omega)
  have note {n : Nat} (hn : n < ex.seq.length) {z : M' T}
      (a : Seen (T := T) ex.trace w.key k ((n+1 : Nat) : Rat))
      (b : Seen (T := T) ex.trace w.val z ((n+1 : Nat) : Rat)) :
      Has (T := T) s k z (hist (n+1)) ∧
      ∀ v, Has (T := T) s k v (hist n) → Grows R w.strict v z := by
    have ka := at_step hn a
    have kb := at_step hn b
    have link := links n hn
    obtain ⟨q,hq,θ,sorted,eq⟩ := followsSteps_instance hv.2.1 hn
    rw [eq] at ka kb link
    have h := observe spec sorted (List.all_eq_true.mp steps q hq) ka kb
    rcases link with ⟨_,none,_⟩ | ⟨pre,post⟩
    · obtain ⟨f,hf,_⟩ := h.1
      rw [none] at hf
      contradiction
    · rw [← pre,← post]; exact h
  have propagate : ∀ n, i+1 ≤ n → n ≤ ex.seq.length →
      ∃ v, Has (T := T) s k v (hist n) ∧ Grows R false x v := by
    intro n lo
    induction lo with
    | refl => exact fun _ => ⟨x,(note hi key₁ val₁).1,.inr ⟨rfl,rfl⟩⟩
    | @step n _ ih =>
      intro hn
      obtain ⟨v,hv',grow⟩ := ih (by omega)
      rcases links n hn with ⟨_,_,same⟩ | ⟨pre,post⟩
      · exact ⟨v,same ▸ hv',grow⟩
      rw [← pre] at hv'
      rw [← post]
      obtain ⟨q,hq,θ,sorted,eq⟩ := followsSteps_instance hv.2.1 (k := n) hn
      rw [eq] at hv' ⊢
      obtain ⟨z,hz,g⟩ := advance spec sorted (List.all_eq_true.mp steps q hq) hv'
      exact ⟨z,hz,compose spec grow g⟩
  obtain ⟨v,held,grow⟩ := propagate j (by omega) (by omega)
  exact compose spec grow ((note hj key₂ val₂).2 v held)

/-- Actions propose token fields by copying an observed key and value
into the same output fact. Only the independent all-rules check is trusted. -/
def proposals (T : Theory) (w : Watch) :=
  (T.protocolAndDeductionRules.flatMap fun r =>
    (r.actions.filterMap (field [w.key])).flatMap fun k =>
      (r.actions.filterMap (field [w.val])).flatMap fun v =>
        r.conclusions.flatMap fun f =>
          f.args.zipIdx.flatMap fun (a,i) =>
            if a == k then f.args.zipIdx.filterMap fun (b,j) =>
              if b == v then some (Columns.mk f.name i j) else none
            else []).eraseDups

def fieldsAt (g : Formula) (i : TimepointVar) : List (Slot × TheoryTerm) :=
  (Antecedent.actions g).flatMap fun (a,j) =>
    if i == j then a.args.zipIdx.map fun (x,n) => ((a.name,n),x) else []

def attempt (T : Theory) (g : Formula) (i j : TimepointVar)
    (strict : Bool) (less : Signature → TheoryTerm → TheoryTerm → Bool)
    (goal : TheoryTerm → TheoryTerm → Bool) :=
  let l := fieldsAt g i
  let r := fieldsAt g j
  l.any fun (kc,a) => r.contains (kc,a) &&
    l.any fun (vc,x) => r.any fun (col,y) => vc == col && goal x y &&
      let w := Watch.mk kc vc strict less
      (proposals T w).any (valid T w)

def bounds (g : Formula) : List (TimepointVar × TimepointVar) :=
  (conjuncts g).filterMap fun
    | .tless i j => some (i,j)
    | _ => none

/-- Equal readings of a strictly increasing counter identify the same
firing. The index of the linear history may itself be established by a
common origin, subject to an explicit alternative in the conclusion. -/
def counter (T : Theory) (g : Formula) (i j : TimepointVar) (ex : Option (Fact TheoryTerm)) :=
  let l := fieldsAt g i
  let r := fieldsAt g j
  T.sig.nat && l.any fun (kc,a) => r.any fun (col,b) =>
    kc == col && l.any fun (vc,x) => r.contains (vc,x) &&
      let w := Watch.mk kc vc true NatReplay.smaller
      (proposals T w).any (valid T w) &&
      (a == b || ex.any fun f => OriginEquality.check T g i j f a b)

def check (T : Theory) (g : Formula) : Formula → Bool
  | .teq i j => attempt T g i j true SubtermInvariant.below (· == ·) || counter T g i j none
  | .or (.teq i j) (.ex (.time k) (.action a u)) => k == u && counter T g i j (some a)
  | .or (.subterm x y) (.eq u v) =>
    x == u && y == v && subtermInFragment T.sig && x.declared T.sig && y.declared T.sig &&
    (bounds g).any fun (i,j) => attempt T g i j false SubtermInvariant.below fun a b => a == x && b == y
  | .subterm x y =>
    T.sig.nat && NatReplay.numericHeadsSafe T.sig &&
    (bounds g).any fun (i,j) => attempt T g i j true NatReplay.smaller fun a b => a == x && b == y
  | _ => false

variable {tr : Trace FV PV T.sig.equations} {θ : Valuation FV PV} {g : Formula}

private theorem seen_field (hg : Sat T.sig tr θ g) {col : Slot} {x : TheoryTerm}
    {i : TimepointVar} (h : (col,x) ∈ fieldsAt g i) :
    Seen (T := T) tr col ((x.inst θ.msg).cls _) (θ.time i) := by
  obtain ⟨⟨a,j⟩,ha,h⟩ := List.mem_flatMap.mp h
  simp only [beq_iff_eq] at h
  split at h <;> try contradiction
  subst j
  obtain ⟨⟨t,n⟩,ht,eq⟩ := List.mem_map.mp h
  cases eq
  refine ⟨_,Antecedent.occurs hg ha,?_⟩
  simp [field,Fact.inst,List.getElem?_map,List.mem_zipIdx_iff_getElem?.mp ht]

private theorem time_lt (hg : Sat T.sig tr θ g) {i j : TimepointVar} (h : (i,j) ∈ bounds g) :
    θ.time i < θ.time j := by
  obtain ⟨p,hp,eq⟩ := List.mem_filterMap.mp h
  cases p <;> try contradiction
  cases eq
  exact Antecedent.conjunct hg hp

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor]

private theorem constructors (ok : SigOK T.sig) : OrderSpec T SubtermInvariant.below
    (fun x y => Below (value ok x) (value ok y)) where
  trans := fun h g => h.trans g
  valid := fun _ h => SubtermInvariant.below_order ok h

omit [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor] in
private theorem unique_time {cmp : Signature → TheoryTerm → TheoryTerm → Bool}
    {kc vc : Slot} {k x : M' T} {i j : Rat}
    (spec : OrderSpec T cmp R) (irr : ¬ R x x)
    (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    (hv : valid T ⟨kc,vc,true,cmp⟩ s)
    (a : Seen (T := T) tr kc k i) (b : Seen (T := T) tr vc x i)
    (c : Seen (T := T) tr kc k j) (d : Seen (T := T) tr vc x j) : i = j := by
  have tri : i < j ∨ i = j ∨ j < i := by grind
  rcases tri with lt | eq | gt
  · rcases ordered spec ht hv a b c d lt with loop | ⟨abs,_⟩
    · exact (irr loop).elim
    · contradiction
  · exact eq
  · rcases ordered spec ht hv c d a b gt with loop | ⟨abs,_⟩
    · exact (irr loop).elim
    · contradiction

private theorem gap_irrefl (ok : SigOK T.sig) (hn : T.sig.nat = true)
    (x : M' T) : ¬ BoundedOrigin.Gap T.sig x x := by
  rintro ⟨u,v,hu,hv,rfl,e⟩
  have h := ok.respects inj_id e
  obtain ⟨a,ha,va⟩ := (hu.ren (ν := id)).valN hn fv (pvOf T.sig)
  obtain ⟨b,hb,vb⟩ := (hv.ren (ν := id)).valN hn fv (pvOf T.sig)
  simp only [BoundedOrigin.numAdd,vl,ren,mval,Term.mapAtoms,Term.valN,List.map_cons,List.map_nil] at h
  rw [appV_tplus hn] at h
  change (ren id u).valN T.sig fv (pvOf T.sig) =
    natAdd ((ren id u).valN T.sig fv (pvOf T.sig)) ((ren id v).valN T.sig fv (pvOf T.sig)) at h
  rw [va,vb,natAdd_natVal ha hb] at h
  have := natVal_inj h
  omega

private theorem counter_sound (ok : SigOK T.sig)
    (ht : IsTrace T.sig T.protocolAndDeductionRules tr) (hg : Sat T.sig tr θ g)
    {i j : TimepointVar} {ex : Option (Fact TheoryTerm)} (hc : counter T g i j ex)
    (no : ∀ f, ex = some f → ¬ ∃ t, tr.actionOccursAt (f.inst _ θ.msg) t) : θ.time i = θ.time j := by
  simp only [counter,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    beq_iff_eq,Bool.or_eq_true,Option.any_eq_true] at hc
  obtain ⟨hn,⟨kc,a⟩,ka,⟨_,b⟩,kb,rfl,⟨vc,x⟩,vx,vy,⟨s,_,hs⟩,eq⟩ := hc
  have same : (a.inst θ.msg).cls T.sig.equations = (b.inst θ.msg).cls _ := by
    rcases eq with rfl | ⟨f,hf,h⟩
    · rfl
    · exact OriginEquality.sound ok hn ht hg h (no f hf)
  have spec : OrderSpec T NatReplay.smaller (BoundedOrigin.Gap T.sig) :=
    ⟨BoundedOrigin.Gap.trans hn, fun hs => BoundedOrigin.gap_of_smaller ok.natsyms hs⟩
  have right := seen_field hg kb
  rw [← same] at right
  exact unique_time spec (gap_irrefl ok hn _) ht hs (seen_field hg ka)
    (seen_field hg vx) right (seen_field hg vy)

theorem sound (ok : SigOK T.sig) (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    (hθ : θ.RespectsSorts T.sig) {p : Formula}
    (hc : check T g p) (hg : Sat T.sig tr θ g) : Sat T.sig tr θ p := by
  unfold check at hc
  split at hc <;> try contradiction
  · rename_i i j
    rcases Bool.or_eq_true_iff.mp hc with hc | hc
    case inr => exact counter_sound ok ht hg hc (by simp)
    simp only [attempt,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at hc
    obtain ⟨⟨kc,a⟩,ka,kb,⟨vc,x⟩,vx,⟨_,_⟩,vy,⟨rfl,rfl⟩,s,_,valid⟩ := hc
    exact unique_time (constructors ok) (ApplicationOrder.irrefl _) ht valid
      (seen_field hg ka) (seen_field hg vx) (seen_field hg kb) (seen_field hg vy)
  · obtain ⟨he,checked⟩ := Bool.and_eq_true_iff.mp hc
    cases beq_iff_eq.mp he
    apply Classical.or_iff_not_imp_right.mpr
    intro no
    apply counter_sound ok ht hg checked
    rintro f h ⟨t,ht⟩
    cases h
    exact no ⟨t,by simpa [Sat,Valuation.updTime] using ht⟩
  · simp only [attempt,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,frag⟩,hx⟩,hy⟩,⟨i,j⟩,hb,⟨kc,a⟩,ka,kb,⟨vc,x⟩,vx,
      ⟨_,y⟩,vy,⟨rfl,rfl,rfl⟩,s,_,valid⟩ := hc
    have lt := time_lt hg hb
    have bx := Term.inst_built ok.natsyms hθ _ hx
    have by' := Term.inst_built ok.natsyms hθ _ hy
    rcases ordered (constructors ok) ht valid (seen_field hg ka) (seen_field hg vx)
        (seen_field hg kb) (seen_field hg vy) lt with sub | ⟨_,eq⟩
    · exact Or.inl ((ok.subterm frag inj_id bx by').mp (SubtermInvariant.of_order sub))
    · exact Or.inr (Msg.cls_eq_iff.mp eq)
  · simp only [attempt,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at hc
    obtain ⟨⟨hn,safe⟩,⟨i,j⟩,hb,⟨kc,a⟩,ka,kb,⟨vc,x⟩,vx,⟨_,y⟩,vy,⟨rfl,rfl,rfl⟩,s,_,valid⟩ := hc
    have spec : OrderSpec T NatReplay.smaller (BoundedOrigin.Gap T.sig) :=
      ⟨BoundedOrigin.Gap.trans hn, fun hs => BoundedOrigin.gap_of_smaller ok.natsyms hs⟩
    rcases ordered spec ht valid (seen_field hg ka) (seen_field hg vx)
        (seen_field hg kb) (seen_field hg vy) (time_lt hg hb) with gap | ⟨abs,_⟩
    · obtain ⟨u,d,hu,hd,ha,hb⟩ := gap
      have sum := Msg.IsNat.plus hu hd
      exact ⟨_,_,⟨.nat _ hn hu,Msg.cls_eq_iff.mp ha,NatReplay.number_normal safe hu⟩,
        ⟨.nat _ hn sum,Msg.cls_eq_iff.mp hb,NatReplay.number_normal safe sum⟩,
        _,_,.refl _,.refl _,.arg (by simp)⟩
    · contradiction

end Tamarin.Cert.LinearGrowth
