import TamarinShared.ProtocolProofs.StateInvariant

namespace Tamarin.Semantics.FiniteRows

abbrev Row := Fact String
abbrev Bindings := List (Var × String)

def read (b : Bindings) : TheoryTerm → Option String
  | .var v => b.lookup v
  | .pub s => some s
  | _ => none

def flat : TheoryTerm → Bool
  | .var _ | .pub _ => true
  | _ => false

def bind (b : Bindings) (v : Var) (s : String) : Option Bindings :=
  match b.lookup v with
  | none => some ((v, s) :: b)
  | some t => if s = t then some b else none

def matchArgs : List TheoryTerm → List String → Bindings → Option Bindings
  | [], [], b => some b
  | .var v :: ts, s :: ss, b => (bind b v s).bind (matchArgs ts ss)
  | .pub p :: ts, s :: ss, b => if p = s then matchArgs ts ss b else none
  | _, _, _ => none

/-- All protocol facts of a closed fixture carry the run identifier first.
Rows store the remaining arguments, which are public constants. -/
def matchRow (p : Fact TheoryTerm) (r : Row) (b : Bindings) : Option Bindings :=
  if p.name = r.name ∧ p.persistent = r.persistent then matchArgs p.args.tail r.args b else none

def join (rows : List Row) : List (Fact TheoryTerm) → Bindings → List Bindings
  | [], b => [b]
  | p :: ps, b => (rows.filterMap fun row => matchRow p row b).flatMap (join rows ps)

def readList (b : Bindings) : List TheoryTerm → Option (List String)
  | [] => some []
  | t :: ts => do
    let s ← read b t
    let ss ← readList b ts
    return s :: ss

def output (p : Fact TheoryTerm) (b : Bindings) : Option Row :=
  (readList b p.args.tail).map fun args => ⟨p.name, p.persistent, args⟩

def goodOutput (rows : List Row) (b : Bindings) (p : Fact TheoryTerm) : Bool :=
  (output p b).any rows.contains

def closed (rows : List Row) (r : Rule) : Bool :=
  (join rows r.premises []).all fun b =>
    (r.conclusions ++ r.actions).all (goodOutput rows b)

variable {F P : Type} [PubConst P] {E : List Equation}
abbrev C (F P : Type) (E : List Equation) := MsgE F P E

def lit (s : String) : C F P E := Msg.cls E (.pub (PubConst.const s) : Msg F P)

def Represented (rows : List Row) (run : C F P E) (f : GFact F P E) : Prop :=
  ∃ r ∈ rows, f = ⟨r.name, r.persistent, run :: r.args.map lit⟩

def Agrees (θ : GSubst F P) (E : List Equation) (b : Bindings) : Prop :=
  ∀ v s, b.lookup v = some s → (θ v).cls E = lit s

variable (inj : ∀ a b, lit (F := F) (P := P) (E := E) a = lit b → a = b)

include inj

private theorem bind_complete (θ : GSubst F P) {b : Bindings} (old : Agrees θ E b)
    (v : Var) (s : String) (eq : (θ v).cls E = lit s) :
    ∃ b', bind b v s = some b' ∧ Agrees θ E b' := by
  unfold bind
  cases h : b.lookup v with
  | none =>
    refine ⟨_, rfl, ?_⟩
    intro w t hw
    by_cases same : v = w
    · subst w
      simpa [List.lookup, eq] using congrArg (Option.map (lit (F := F) (P := P) (E := E))) hw
    · apply old w t
      have ne : (w == v) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
      simpa [List.lookup, ne] using hw
  | some t =>
    obtain rfl := inj s t (eq.symm.trans (old v t h))
    exact ⟨_, by simp, old⟩

private theorem matchArgs_complete (θ : GSubst F P) :
    ∀ ts ss b, ts.all flat = true → Agrees θ E b →
      ts.map (fun x => (x.inst θ).cls E) = ss.map lit →
      ∃ b', matchArgs ts ss b = some b' ∧ Agrees θ E b'
  | [], [], b, _, hb, _ => ⟨b, rfl, hb⟩
  | [], _ :: _, _, _, _, eq | _ :: _, [], _, _, _, eq => by simp at eq
  | t :: ts, s :: ss, b, good, hb, eq => by
    simp only [List.map_cons, List.cons.injEq] at eq
    simp only [List.all_cons, Bool.and_eq_true] at good
    cases t with
    | var x =>
      obtain ⟨b₁, hm, agree⟩ := bind_complete inj θ hb x s eq.1
      obtain ⟨b₂, result, agrees⟩ := matchArgs_complete θ ts ss b₁ good.2 agree eq.2
      exact ⟨b₂, by simp [matchArgs, hm, result], agrees⟩
    | pub p =>
      obtain rfl := inj p s eq.1
      simpa [matchArgs] using matchArgs_complete θ ts ss b good.2 hb eq.2
    | app f xs => exact Bool.noConfusion good.1
    | fresh v => nomatch v

theorem join_complete (θ : GSubst F P) (rows : List Row) (run : C F P E) :
    ∀ ps b, (∀ p ∈ ps, p.args.tail.all flat = true) → Agrees θ E b →
      (∀ p ∈ ps, Represented rows run (p.inst E θ)) →
      ∃ b' ∈ join rows ps b, Agrees θ E b'
  | [], b, _, hb, _ => ⟨b, .head _, hb⟩
  | p :: ps, b, good, hb, modeled => by
    obtain ⟨row, member, same⟩ := modeled p (.head _)
    have eq := congrArg (fun f : GFact F P E => f.args.tail) same
    change (p.args.map (fun t => (t.inst θ).cls E)).tail = row.args.map lit at eq
    have tail : (p.args.map (fun t => (t.inst θ).cls E)).tail = p.args.tail.map (fun t => (t.inst θ).cls E) := by cases p.args <;> rfl
    rw [tail] at eq
    obtain ⟨b₁, matched, hb₁⟩ := matchArgs_complete inj θ _ _ _ (good p (.head _)) hb eq
    have name := congrArg Fact.name same
    have pers := congrArg Fact.persistent same
    have hit : matchRow p row b = some b₁ := by
      simpa [matchRow, show p.name = row.name from name, show p.persistent = row.persistent from pers] using matched
    obtain ⟨b₂, here, agree⟩ := join_complete θ rows run ps b₁ (fun x hx => good x (.tail _ hx))
      hb₁ (fun x hx => modeled x (.tail _ hx))
    exact ⟨b₂, List.mem_flatMap.mpr ⟨b₁, List.mem_filterMap.mpr ⟨row, member, hit⟩, here⟩, agree⟩

omit inj

theorem read_sound {θ : GSubst F P} {b : Bindings} (h : Agrees θ E b) :
    ∀ t s, read b t = some s → (t.inst θ).cls E = lit s
  | .var x, s, eq => h x s eq
  | .pub _, _, eq => by cases eq; rfl
  | .app _ _, _, eq => nomatch eq

private theorem readList_sound {θ : GSubst F P} {b : Bindings} (h : Agrees θ E b) :
    ∀ (ts : List TheoryTerm) (ss : List String), readList b ts = some ss → ts.map (fun t => (t.inst θ).cls E) = ss.map lit
  | [], _, eq => by cases eq; rfl
  | t :: ts, _, eq => by
    simp only [readList, Option.bind_eq_bind, Option.bind_eq_some_iff] at eq
    obtain ⟨s, hs, ss, hss, last⟩ := eq
    cases last
    exact (List.cons.injEq _ _ _ _).mpr ⟨read_sound h t s hs, readList_sound h ts ss hss⟩

theorem output_sound {θ : GSubst F P} {b : Bindings} (h : Agrees θ E b)
    {row : Row} {p : Fact TheoryTerm} (out : output p b = some row)
    {run : C F P E} (head : (p.inst E θ).args.head? = some run) :
    p.inst E θ = ⟨row.name, row.persistent, run :: row.args.map lit⟩ := by
  obtain ⟨ss, equal, rfl⟩ := Option.map_eq_some_iff.mp out
  have rest := readList_sound h _ _ equal
  cases hx : p.args with
  | nil => simp [Fact.inst, hx] at head
  | cons t ts =>
    simp [Fact.inst, hx] at head
    simp only [hx, List.tail_cons] at rest
    simp [Fact.inst, hx, head, rest]

/-- A table closed under joins of flat rule premises covers every conclusion
and action of each corresponding concrete rule instance. -/
theorem closed_sound (inj : ∀ a b, lit (F := F) (P := P) (E := E) a = lit b → a = b)
    (θ : GSubst F P) {r : Rule} {rows : List Row} {run : C F P E}
    (checked : closed rows r = true) (simple : ∀ p ∈ r.premises, p.args.tail.all flat = true)
    (pre : ∀ p ∈ r.premises, Represented rows run (p.inst E θ)) :
    ∀ q ∈ r.conclusions ++ r.actions, (q.inst E θ).args.head? = some run →
      Represented rows run (q.inst E θ) := by
  obtain ⟨b, hb, agree⟩ := join_complete inj θ rows run r.premises [] simple (by simp [Agrees]) pre
  intro q hq head
  have good := List.all_eq_true.mp (List.all_eq_true.mp checked b hb) q hq
  cases out : output q b with
  | none => simp [goodOutput, out] at good
  | some row => exact ⟨row, by simpa [goodOutput, out] using good, output_sound agree out head⟩

end Tamarin.Semantics.FiniteRows
