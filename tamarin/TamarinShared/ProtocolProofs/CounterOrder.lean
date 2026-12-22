import TamarinShared.ProtocolProofs.OrderedBudget
import TamarinShared.ProtocolProofs.QuotientAC

namespace Tamarin.Semantics.CounterOrder
open scoped Classical

structure Names where
  state : String
  changed : String
  unchanged : String

def Names.label (n : Names) (changed : Bool) := if changed then n.changed else n.unchanged

variable {α : Type}

/-- The state and observations carry the owner and the counter in fields zero and two. -/
def project (name : String) (f : Fact α) : Option (α × α) :=
  if f.name = name then match f.args with
    | k :: _ :: x :: _ => some (k,x)
    | _ => none
  else none

def rows (name : String) (xs : List (Fact α)) := xs.filterMap (project name)

variable {F P : Type} [PubConst P] {T : Theory}
private abbrev Q (F P : Type) (T : Theory) := MsgE F P T.sig.equations
private abbrev G (F P : Type) (T : Theory) := GroundRuleInstance F P T.sig.equations
private abbrev inputs (g : G F P T) := g.premises.filter (fun f => !f.persistent)
private abbrev cls := Msg.cls (FreshValue := F) (PublicConstant := P) T.sig.equations
private noncomputable abbrev plus (op : String) := MsgE.binary (F := F) (P := P) (E := T.sig.equations) op

/-- The extension operation can be built-in multiset union or a declared
associative function. Growth records a well-sorted witness for the difference. -/
def Strict (T : Theory) (x y : Q F P T) (op : String := "union") :=
  ∃ d : Msg F P, d.Built T.sig ∧ y = plus (T := T) op x (cls (T := T) d)
def Weak (T : Theory) (x y : Q F P T) (op : String := "union") := y = x ∨ Strict T x y op

omit [PubConst P] in
theorem advanceWith {op : String} (decl : T.sig.hasSym op 2 = true)
    (assoc : (acEqs op)[0]'(by simp [acEqs]) ∈ T.sig.equations)
    {x y z : Q F P T} (a : Weak T x y op) (b : Strict T y z op) : Strict T x z op := by
  rcases a with rfl | ⟨d,hd,rfl⟩
  · exact b
  · obtain ⟨e,he,rfl⟩ := b
    refine ⟨.app op [d,e],.app _ _ decl ?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact List.mem_singleton.mp hv ▸ he
    · simp only [cls,Msg.cls_binary]
      exact (MsgE.associative_binary op assoc).assoc ..

/-- A seed creates a single state. Each later observation accompanies a
single linear update with the same owner. Rules that spend a state without
replacing or observing it are also allowed. -/
inductive Step (n : Names) (g : G F P T) (op : String := "union") : Prop where
  | idle (out : rows n.state g.conclusions = [])
      (quiet : ∀ b, rows (n.label b) g.actions = [])
  | mint (k v : Q F P T) (out : rows n.state g.conclusions = [(k,v)])
      (fresh : 0 < lfacts g.premises ⟨"Fr",false,[k]⟩)
      (quiet : ∀ b, rows (n.label b) g.actions = [])
  | move (k x y : Q F P T) (input : rows n.state (inputs g) = [(k,x)])
      (out : rows n.state g.conclusions = [(k,y)]) (grows : Weak T x y op)
      (observed : ∀ b kv, kv ∈ rows (n.label b) g.actions → kv = (k,y))
      (increases : rows n.changed g.actions ≠ [] → Strict T x y op)

def relevant (n : Names) (r : Rule) : Bool :=
  r.conclusions.any (·.name == n.state) ||
    r.actions.any (fun f => f.name == n.changed || f.name == n.unchanged)

private theorem absent {xs : List (Fact TheoryTerm)} {tag : String} (σ : GSubst F P)
    (miss : ∀ f ∈ xs, f.name ≠ tag) :
    rows tag (xs.map (Fact.inst T.sig.equations σ)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro kv mem
  obtain ⟨_,hin,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hin
  simp [project,Fact.inst,miss f hf] at hit

theorem idleWith (op : String) (n : Names) (r : Rule) (σ : GSubst F P)
    (miss : ¬ relevant n r = true) : Step (T := T) n (r.inst T.sig.equations σ) op := by
  refine .idle (absent σ ?_) (fun b => absent σ ?_)
  · intro f hf eq
    exact miss (Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨f,hf,beq_iff_eq.mpr eq⟩)))
  · intro f hf eq
    apply miss
    apply Bool.or_eq_true_iff.mpr
    right
    apply List.any_eq_true.mpr
    refine ⟨f,hf,?_⟩
    cases b <;> simp_all [Names.label]

private theorem count_rows (p : α × α → Bool) (name : String) (xs : List (Fact α)) :
    xs.countP (fun f => (project name f).any p) = (rows name xs).countP p := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    cases h : project name f <;> simp [rows,List.countP_cons,h,rows] at ih ⊢ <;> omega

/-- Recover strict or weak growth between two observed updates for one owner. -/
theorem orderedWith (op : String) {tr : Trace F P T.sig.equations} (n : Names)
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (decl : T.sig.hasSym op 2 = true) (assoc : (acEqs op)[0]'(by simp [acEqs]) ∈ T.sig.equations)
    (steps : ∀ r ∈ T.protocolAndDeductionRules ++ [freshRule], ∀ σ t, FiringAt T tr t r σ → Step (T := T) n (r.inst T.sig.equations σ) op)
    {key a b : Q F P T} {early late : Bool} {i j : Rat} {f h}
    (fp : project (n.label early) f = some (key,a)) (hp : project (n.label late) h = some (key,b))
    (seen : tr.actionOccursAt f i) (seen' : tr.actionOccursAt h j) (before : i < j) :
    if late then Strict T a b op else Weak T a b op := by
  classical
  apply Classical.byContradiction
  intro bad
  let all := fun (kv : Q F P T × Q F P T) => decide (kv.1 = key)
  let small := fun (kv : Q F P T × Q F P T) => decide (kv.1 = key ∧ ¬Weak T a kv.2 op)
  apply OrderedBudget.excludes valid clean key (fun f => (project n.state f).any all)
    (fun f => (project n.state f).any small) _ seen seen' before
  · intro r hr σ t fire
    let g := r.inst T.sig.equations σ
    let money := lfacts g.premises ⟨"Fr",false,[key]⟩
    change (g.conclusions.countP _ ≤ (inputs g).countP _ + money) ∧
      (g.conclusions.countP _ ≤ (inputs g).countP _ + money) ∧
      (f ∈ g.actions → 1 + g.conclusions.countP _ ≤ (inputs g).countP _ + money) ∧
      (h ∈ g.actions → 1 ≤ (inputs g).countP _ + money)
    simp only [count_rows]
    have first (mem : f ∈ g.actions) : (key,a) ∈ rows (n.label early) g.actions :=
      List.mem_filterMap.mpr ⟨f,mem,fp⟩
    have last (mem : h ∈ g.actions) : (key,b) ∈ rows (n.label late) g.actions :=
      List.mem_filterMap.mpr ⟨h,mem,hp⟩
    have shape : Step (T := T) n g op := steps r hr σ t fire
    cases shape with
    | idle out quiet =>
      simp only [out,List.countP_nil,Nat.zero_le,true_and]
      exact ⟨fun h => False.elim (List.not_mem_nil (quiet early ▸ first h)),
        fun h => False.elim (List.not_mem_nil (quiet late ▸ last h))⟩
    | mint k v out fresh quiet =>
      have l (h : f ∈ g.actions) : False := List.not_mem_nil (quiet early ▸ first h)
      have r (mem : h ∈ g.actions) : False := List.not_mem_nil (quiet late ▸ last mem)
      simp only [out,List.countP_cons,List.countP_nil,all,small,decide_eq_true_eq]
      by_cases eq : k = key
      · subst k
        change 0 < money at fresh
        grind only
      · grind only
    | move k x y input out grow obs inc =>
      have one (mem : f ∈ g.actions) : key = k ∧ a = y := Prod.mk.inj (obs _ _ (first mem))
      have two (mem : h ∈ g.actions) : key = k ∧ b = y := Prod.mk.inj (obs _ _ (last mem))
      have mono (old : Weak T a x op) : Weak T a y op := by
        rcases grow with rfl | s
        · exact old
        · exact Or.inr (advanceWith decl assoc old s)
      have smallAtEnd (mem : h ∈ g.actions) : ¬Weak T a x op := by
        intro old
        have eq := (two mem).2
        apply bad
        cases late with
        | false => exact eq ▸ mono old
        | true =>
          have nonempty : rows n.changed g.actions ≠ [] := List.ne_nil_of_mem (last mem)
          exact eq ▸ advanceWith decl assoc old (inc nonempty)
      have reflW : Weak T a a op := Or.inl rfl
      simp only [input,out,List.countP_cons,List.countP_nil,all,small,decide_eq_true_eq]
      grind only
  · intro f selected
    cases h : project n.state f <;> simp_all [all,small]

/-! Specializations for the built-in multiset operation. -/

omit [PubConst P] in
theorem advance (decl : T.sig.hasSym "union" 2 = true)
    (assoc : (acEqs "union")[0]'(by decide) ∈ T.sig.equations)
    {x y z : Q F P T} (a : Weak T x y) (b : Strict T y z) : Strict T x z :=
  advanceWith (op := "union") decl assoc a b

theorem idle_of_irrelevant (n : Names) (r : Rule) (σ : GSubst F P)
    (miss : ¬ relevant n r = true) : Step (T := T) n (r.inst T.sig.equations σ) :=
  idleWith "union" n r σ miss

theorem ordered {tr : Trace F P T.sig.equations} (n : Names)
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (decl : T.sig.hasSym "union" 2 = true) (assoc : (acEqs "union")[0]'(by decide) ∈ T.sig.equations)
    (steps : ∀ r ∈ T.protocolAndDeductionRules ++ [freshRule], ∀ σ t, FiringAt T tr t r σ → Step (T := T) n (r.inst T.sig.equations σ))
    {key a b : Q F P T} {early late : Bool} {i j : Rat} {f h}
    (fp : project (n.label early) f = some (key,a)) (hp : project (n.label late) h = some (key,b))
    (seen : tr.actionOccursAt f i) (seen' : tr.actionOccursAt h j) (before : i < j) :
    if late then Strict T a b else Weak T a b :=
  orderedWith "union" n valid clean decl assoc steps fp hp seen seen' before

end Tamarin.Semantics.CounterOrder
