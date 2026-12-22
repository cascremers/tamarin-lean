import TamarinCertCore.NatReplay
import TamarinDyLean.Cert.GuardedOrigin

/-! Check an earlier group of actions with an existential counter below
the observation's counter. An invariant on a fact carries the other
fields unchanged and the witness counter at most the fact's counter.
Every producer must establish the group or inherit it from a premise
whose counter is no larger. -/
namespace Tamarin.Cert.BoundedOrigin
open Tamarin.Semantics TamarinDyLean ActionInvariant DY
set_option autoImplicit false

abbrev Q (sig : Signature) := MsgE FV PV sig.equations
/-- A missing argument is a hole for the shared existential witness. -/
abbrev Family (α : Type) := List (Semantics.Fact (Option α))
abbrev Facts := List (Semantics.Fact TheoryTerm)
abbrev numAdd (a b : M) : M := .app BuiltinConstant.natPlus [a,b]

variable {sig : Signature} {T : Theory} {σ τ : GSubst FV PV}

/-- Keep a positive difference until the final subterm proof. -/
def Gap (sig : Signature) (a b : Q sig) :=
  ∃ x d : M, x.IsNat ∧ d.IsNat ∧ a = x.cls sig.equations ∧ b = (numAdd x d).cls sig.equations

theorem Gap.trans {a b c : Q sig} (hn : sig.nat)
    (ab : Gap sig a b) (bc : Gap sig b c) : Gap sig a c := by
  obtain ⟨x,d,hx,hd,rfl,rfl⟩ := ab
  obtain ⟨y,e,_,he,eq,rfl⟩ := bc
  refine ⟨x,numAdd d e,hx,.plus hd he,rfl,?_⟩
  have assoc := (sigAxioms sig).eqE_assoc (f := BuiltinConstant.natPlus)
    (by simp [sigSyms,acNames,hn]) x d e
  rw [Msg.cls_eq_iff.mpr (assoc.mono (F := sig.equations) (fun _ => Signature.acEquations_sub))]
  rw [Msg.cls_app, Msg.cls_app]
  simp [numAdd] at eq
  simp only [List.map_cons, List.map_nil, eq]

theorem gap_of_smaller (hn : NatSyms sig) (hs : σ.RespectsSorts sig)
    {a b : TheoryTerm} (h : NatReplay.smaller sig a b) :
    Gap sig ((a.inst σ).cls _) ((b.inst σ).cls _) := by
  simp only [NatReplay.smaller, Bool.and_eq_true, Option.any_eq_true] at h
  obtain ⟨_,d,_,⟨ha,hd⟩,he⟩ := h
  exact ⟨_,_,NatReplay.sort_ok hn hs ha,NatReplay.sort_ok hn hs hd,rfl,
    Msg.cls_eq_iff.mpr (Cert.Term.eqv_sig sig σ he)⟩

def convert {α β : Type} (v : α → β) (fs : Family α) : Family β :=
  fs.map (render (Option.map v))

def plug {α : Type} (fs : Family α) (x : α) : List (Semantics.Fact α) :=
  fs.map (render (·.getD x))

theorem compose {α β γ : Type} (v : α → β) (w : β → γ) (fs : Family α) :
    convert w (convert v fs) = convert (w ∘ v) fs := by
  simp [convert,render,List.map_map,Function.comp_def]

def value (sig : Signature) (σ : GSubst FV PV) (t : TheoryTerm) := (t.inst σ).cls sig.equations

theorem convert_fill (fs : Family Slot) (xs : List TheoryTerm) :
    convert (value sig σ) (convert (fillArg xs) fs) =
      convert (groundArg (xs.map (value sig σ))) fs := by
  rw [compose]
  congr 1
  exact funext (fillArg_inst xs σ)

theorem plug_value (fs : Family TheoryTerm) (t : TheoryTerm) :
    plug (convert (value sig σ) fs) (value sig σ t) =
      (plug fs t).map (Semantics.Fact.inst sig.equations σ) := by
  simp only [plug,convert,render,Semantics.Fact.inst,List.map_map,Function.comp_def]
  congr 1
  funext f
  congr 2
  funext x
  cases x <;> rfl

/-- A state predicate is conditional on an optional public label. A variable
in the label field cannot exclude a producer. -/
structure Frame where
  name : String
  column : Nat
  label : Option (Nat × String)
  pattern : Family Slot

def labeled (s : Frame) (xs : List TheoryTerm) : Bool :=
  s.label.all fun (k,x) => xs[k]? == some (.pub x)

def apart (s : Frame) (xs : List TheoryTerm) : Bool :=
  s.label.any fun (k,x) => xs[k]?.any fun
    | .pub y => x != y
    | _ => false

/-- Establish the actions in this firing, possibly after looking through
one other premise to reduce a projection. -/
def direct (T : Theory) (r : Semantics.Rule) (fs : Facts) :=
  produces T (fun _ => false) [] r [(false,fs)] false

def link (sig : Signature) (s : Frame) (goals : Family TheoryTerm) (b : TheoryTerm)
    (strict : Bool) (f : Semantics.Fact TheoryTerm) : Bool :=
  f.name == s.name && labeled s f.args &&
    convert (fillArg f.args) s.pattern == goals && f.args[s.column]?.any fun a =>
      (!strict && a == b) || NatReplay.smaller sig a b

def preserved (T : Theory) (s : Frame) : Bool :=
  (T.producers s.name).all fun (r,f) => apart s f.args || f.args[s.column]?.any fun t =>
    let goals := convert (fillArg f.args) s.pattern
    r.premises.any (link T.sig s goals t false) || direct T r (plug goals t)

def choices (f : Semantics.Fact TheoryTerm) (goals : Family TheoryTerm) : List Frame :=
  let labels := none :: f.args.zipIdx.filterMap fun (t,k) =>
    match t with
    | .pub c => some (some (k,c))
    | _ => none
  let pattern := convert (slot f.args) goals
  (List.range f.args.length).flatMap fun col =>
    labels.map fun l => ⟨f.name,col,l,pattern⟩

def step (T : Theory) (r : Semantics.Rule) (goals : Family TheoryTerm) (b : TheoryTerm) :=
  r.premises.any fun f => (choices f goals).any fun s =>
    link T.sig s goals b true f && preserved T s

variable {ex : Execution FV PV T.sig.equations} {r : Semantics.Rule} {i : Nat}
  {s : Frame} {fs : Facts}

theorem direct_sound (hv : ex.Valid T.sig T.protocolAndDeductionRules)
    (fire : Execution.Fired T ex i r σ) (h : direct T r fs) :
    ∃ u ≤ (↑(i+1) : Rat), ∀ a ∈ fs, ex.trace.actionOccursAt (a.inst _ σ) u := by
  have noExclusions : Excludes T.sig.equations (fun _ => false)
      (transform (Semantics.Fact.inst T.sig.equations σ) [(false,fs)]) := by
    intro _ _ h
    contradiction
  have seen := ActionInvariant.seen noExclusions hv fire
    (fun _ _ _ hs => (List.not_mem_nil hs).elim) h (fun _ h => h)
  obtain ⟨q,hq,u,le,_,acts⟩ := seen
  simp only [transform,List.map_cons,List.map_nil,List.mem_singleton] at hq
  subst q
  exact ⟨u,le,fun a ha => acts _ (List.mem_map_of_mem ha)⟩

section
variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor]

theorem not_apart (ok : SigOK sig) {xs ys : List TheoryTerm}
    (label : labeled s xs) (eq : xs.map (value sig σ) = ys.map (value sig τ)) :
    ¬ apart s ys := by
  intro h
  simp only [apart,Option.any_eq_true] at h
  obtain ⟨⟨k,x⟩,hk,y,hy,ne⟩ := h
  cases y <;> try contradiction
  simp [labeled,hk] at label
  have e := congrArg (fun vs => vs[k]?) eq
  simp [List.getElem?_map,label,hy,value] at e
  have v := ok.respects inj_id e
  rw [Semantics.Term.inst_pub,Semantics.Term.inst_pub,vl_pub,vl_pub] at v
  exact (bne_iff_ne.mp ne) (String.toByteArray_inj.mp (pvOf_inj v))

def mask (x : Var) (t : TheoryTerm) := if t == .var x then none else some t

def actions (x : Var) : Formula → Family TheoryTerm
  | .and p q => actions x p ++ actions x q
  | .action a _ => [render (mask x) a]
  | _ => []

def bounds : Formula → List TheoryTerm
  | .and p q => bounds p ++ bounds q
  | .subterm _ b => [b]
  | _ => []

def accepts (x : Var) (t j : TimepointVar) (b : TheoryTerm) : Formula → Bool
  | .and p q => accepts x t j b p && accepts x t j b q
  | .action a u => u == j && a.args.all (fun z => z == .var x || !z.vars.contains x)
  | .tless u v => u == j && v == t
  | .subterm a c => a == .var x && b == c
  | _ => false

def solves (T : Theory) (pos : Facts) (goals : Family TheoryTerm) (b : TheoryTerm) : Bool :=
  let p := convert (slot (args pos)) goals
  let k := slot (args pos) b
  !pos.isEmpty && convert (fillArg (args pos)) p == goals && fillArg (args pos) k == b &&
    (T.protocolAndDeductionRules ++ [freshRule]).all fun r =>
      (rows r pos).all fun xs => step T r (convert (fillArg xs) p) (fillArg xs k)

def check (T : Theory) (t : TimepointVar) (pos : Facts) : Formula → Bool
  | .ex (.msg x) (.ex (.time j) p) =>
    T.sig.nat && NatReplay.numericHeadsSafe T.sig && (x.sort == .msg || x.sort == .nat) && t != j &&
      (bounds p).any fun b => !b.vars.contains x && accepts x t j b p && solves T pos (actions x p) b
  | _ => false

def Observed (sig : Signature) (tr : Trace FV PV sig.equations)
    (goals : Family (Q sig)) (bound : Q sig) (t : Rat) :=
  ∃ (m : Q sig) (u : Rat), Gap sig m bound ∧ u < t ∧
    ∀ a ∈ plug goals m, tr.actionOccursAt a u

theorem follow (ok : SigOK T.sig) (hn : T.sig.nat)
    (hv : ex.Valid T.sig T.protocolAndDeductionRules)
    (valid : preserved T s) {goals : Family TheoryTerm} {b : TheoryTerm}
    {bound : Q T.sig} {strict : Bool}
    (fire : Execution.Fired T ex i r σ) {f : Semantics.Fact TheoryTerm}
    (hf : f ∈ r.premises) (edge : link T.sig s goals b strict f)
    (before : (strict ∧ value T.sig σ b = bound) ∨ Gap T.sig (value T.sig σ b) bound) :
    Observed T.sig ex.trace (convert (value T.sig σ) goals) bound ↑(i+1) := by
  induction i using Nat.strongRecOn generalizing r σ f goals b strict with
  | ind i ih =>
    simp only [link,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Option.any_eq_true] at edge
    obtain ⟨⟨⟨name,label⟩,rfl⟩,a,ha,diff⟩ := edge
    have gap : Gap T.sig (value T.sig σ a) bound := by
      rcases diff with ⟨neg,rfl⟩ | diff
      · exact before.resolve_left (fun h => by simp [h.1] at neg)
      have ab := gap_of_smaller ok.natsyms (fire.firingAt hv).sorted diff
      exact before.elim (fun h => h.2 ▸ ab) (ab.trans hn)
    obtain ⟨⟨parent,out⟩,hr,τ,j,hj,prior,eq⟩ := fire.origin hv f hf
    rw [name] at hr
    have all := List.all_eq_true.mp valid _ hr
    have same : f.args.map (value T.sig σ) = out.args.map (value T.sig τ) :=
      congrArg Semantics.Fact.args eq.symm
    simp only [Bool.or_eq_true,Option.any_eq_true,List.any_eq_true] at all
    obtain ⟨u,hu,h⟩ := all.resolve_left (not_apart ok label same)
    have index := congrArg (fun vs => vs[s.column]?) same
    simp only [List.getElem?_map,ha,hu,Option.map_some,Option.some.injEq] at index
    rw [index] at gap
    rw [convert_fill,same,← convert_fill]
    have lt : ((j+1 : Nat) : Rat) < ↑(i+1) := by exact_mod_cast Nat.succ_lt_succ hj
    rcases h.symm with now | ⟨p,hp,next⟩
    · obtain ⟨v,le,act⟩ := direct_sound hv prior now
      refine ⟨_,v,gap,by grind,?_⟩
      change ∀ a ∈ plug _ (value T.sig τ u), _
      rw [plug_value]
      intro a haa
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp haa
      exact act c hc
    obtain ⟨m,v,mg,hv',act⟩ := ih j hj prior hp next (.inr gap)
    exact ⟨m,v,mg,by grind,act⟩

variable {tr : Trace FV PV T.sig.equations} {θ : Valuation FV PV} {t : TimepointVar}

theorem solves_sound (ok : SigOK T.sig) (hn : T.sig.nat)
    (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    {pos : Facts} {goals : Family TheoryTerm} {b : TheoryTerm}
    (hc : solves T pos goals b) (hg : ∀ a ∈ pos, tr.actionOccursAt (a.inst _ θ.msg) (θ.time t)) :
    Observed T.sig tr (convert (value T.sig θ.msg) goals) (value T.sig θ.msg b) (θ.time t) := by
  obtain ⟨ex,hv,rfl⟩ := ht
  simp only [solves,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,step,List.any_eq_true] at hc
  obtain ⟨⟨⟨pos',back⟩,upper⟩,hc⟩ := hc
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil pos (show pos ≠ [] by simpa using pos')
  obtain ⟨⟨r,x⟩,hr,σ,i,fire,time,_⟩ := Execution.fired_of_action (T := T) hv (hg a ha)
  rw [time] at hg ⊢
  simp only [Theory.emitters,List.mem_flatMap,List.mem_map,List.mem_filter,
    Prod.mk.injEq,beq_iff_eq] at hr
  obtain ⟨r',hr,_,_,rfl,rfl⟩ := hr
  obtain ⟨ys,hy,eq⟩ := rows_complete (fire.firingAt hv) hg
  obtain ⟨f,hf,s,_,edge,valid⟩ := hc _ hr ys hy
  change (args pos).map (value T.sig θ.msg) = ys.map (value T.sig σ) at eq
  have v : value T.sig σ (fillArg ys (slot (args pos) b)) = value T.sig θ.msg b := by
    unfold value
    unfold value at eq
    rw [fillArg_inst,← eq,← fillArg_inst,upper]
  have h := follow ok hn hv valid fire hf edge (.inl ⟨rfl,v⟩)
  rw [convert_fill,← eq,← convert_fill,back] at h
  exact h

end

variable {θ : Valuation FV PV} {t : TimepointVar} {tr : Trace FV PV T.sig.equations}

theorem unchanged {x : Var} {a : TheoryTerm} {m : M} (h : x ∉ a.vars) :
    a.inst (θ.updMsg x m).msg = a.inst θ.msg := by
  apply Cert.Term.inst_congr_vars
  intro y hy
  simp [Valuation.updMsg,show y ≠ x from fun e => h (e ▸ hy)]

theorem mask_sound {x : Var} {a : Semantics.Fact TheoryTerm} {m : M}
    (h : a.args.all fun z => z == .var x || !z.vars.contains x) :
    render (·.getD (m.cls sig.equations))
      (render (Option.map (value sig θ.msg)) (render (mask x) a)) =
    a.inst sig.equations (θ.updMsg x m).msg := by
  simp only [render,Semantics.Fact.inst,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro z hz
  have hh := List.all_eq_true.mp h z hz
  by_cases eq : z = .var x
  · simp [mask,eq,Valuation.updMsg,Semantics.Term.inst_var]
  have free : x ∉ z.vars := by simpa [eq] using hh
  simp [mask,eq,unchanged free,value]

theorem accepts_sound {x : Var} {j : TimepointVar} {b : TheoryTerm} {p : Formula}
    {m : M} {u : Rat} (ne : t ≠ j) (lt : u < θ.time t)
    (small : Subterm T.sig m (b.inst (θ.updMsg x m).msg))
    (hc : accepts x t j b p)
    (seen : ∀ a ∈ plug (convert (value T.sig θ.msg) (actions x p)) (m.cls _), tr.actionOccursAt a u) :
    Sat T.sig tr ((θ.updMsg x m).updTime j u) p := by
  induction p with
  | and p q ih jh =>
    simp only [accepts,Bool.and_eq_true] at hc
    rw [Sat]
    simp only [actions,plug,convert,List.map_append,List.mem_append] at seen
    exact And.intro (ih hc.1 fun a h => seen a (.inl h)) (jh hc.2 fun a h => seen a (.inr h))
  | action a i =>
    simp only [accepts,Bool.and_eq_true,beq_iff_eq] at hc
    obtain ⟨rfl,h⟩ := hc
    simp only [actions,plug,convert,List.map_cons,List.map_nil,mask_sound h] at seen
    simpa [Sat,Valuation.updTime] using seen _ (List.mem_singleton_self _)
  | subterm a c =>
    simp only [accepts,Bool.and_eq_true,beq_iff_eq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    simpa [Sat,Valuation.updTime,Valuation.updMsg,Semantics.Term.inst_var] using small
  | tless i k =>
    simp only [accepts,Bool.and_eq_true,beq_iff_eq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    simpa [Sat,Valuation.updTime,Valuation.updMsg,ne] using lt
  | _ => simp [accepts] at hc

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor]

theorem sound (ok : SigOK T.sig) (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    {pos : Facts} {p : Formula} (hc : check T t pos p)
    (hg : ∀ a ∈ pos, tr.actionOccursAt (a.inst _ θ.msg) (θ.time t)) :
    Sat T.sig tr θ p := by
  unfold check at hc
  split at hc <;> try contradiction
  rename_i x j p
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,List.any_eq_true] at hc
  obtain ⟨⟨⟨⟨hn,safe⟩,sort⟩,ne⟩,b,_,⟨free,hp⟩,solved⟩ := hc
  obtain ⟨_,u,⟨m,d,hm,hd,rfl,bound⟩,lt,seen⟩ := solves_sound ok hn ht solved hg
  refine ⟨m,?_,u,accepts_sound ne lt ?_ hp seen⟩
  · rcases sort with h | h <;> rw [h]
    · exact Msg.Built.nat _ hn hm
    · exact hm
  rw [unchanged (show x ∉ b.vars by simpa using free)]
  have sum := Msg.IsNat.plus hm hd
  exact ⟨_,_,⟨.nat _ hn hm,.refl _,NatReplay.number_normal safe hm⟩,
    ⟨.nat _ hn sum,Msg.cls_eq_iff.mp bound,NatReplay.number_normal safe sum⟩,
    _,_,.refl _,.refl _,.arg (by simp)⟩

end Tamarin.Cert.BoundedOrigin
