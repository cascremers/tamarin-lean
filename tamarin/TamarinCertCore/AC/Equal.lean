/-
  Equality of terms modulo the axioms, decided.

  The semantics compares messages modulo the equations, among them the axioms of the AC and
  commutative symbols (`Cert/AC/Canon.lean`). The canonical representative `cn` of that file
  is chosen, not computed; where the checker itself compares two terms of a system — an
  equation that a guard needs, an action against the actions of a node, two facts that make
  two nodes one — it uses the comparison of this file:

  * `Term.acEq S n s t`: `s` and `t` are equal as terms, or they apply the same symbol and
    their arguments are equal in this sense: in order for a free symbol, in either order for
    a commutative one, and as multisets of the arguments of the nested applications for an
    AC symbol (`Term.flatN`). `n` bounds the depth; below it the comparison is syntactic.
  * `Term.eqv`, `Fact.eqv`: the comparison with the depth `eqvDepth`, of terms and of facts.

  `Term.acEq_sound`: terms that compare equal have instances equal modulo the axioms, under
  every valuation. `Fact.eqv_instC`: facts that compare equal have the same instance by
  canonical representatives. For a signature without AC and commutative symbols the
  comparison holds of syntactically equal terms only, and the theorems do not distinguish
  the cases.
-/
import TamarinCertCore.Rename

namespace Tamarin.Cert

open Tamarin.Semantics

/-- The arguments of the nested applications of `f` to two arguments at the top of a term,
    to the depth `n`. -/
def Term.flatN (f : FunctionSymbolName) : Nat → TheoryTerm → List TheoryTerm
  | n + 1, .app g [a, b] => if g = f then Term.flatN f n a ++ Term.flatN f n b else [.app g [a, b]]
  | _, t => [t]

/-- Remove the first term of the list that `eq` relates `a` to. -/
def removeBy (eq : TheoryTerm → TheoryTerm → Bool) (a : TheoryTerm) :
    List TheoryTerm → Option (List TheoryTerm)
  | [] => none
  | b :: l => if eq a b then some l else (removeBy eq a l).map (b :: ·)

/-- The lists are equal as multisets, up to `eq`. -/
def permBy (eq : TheoryTerm → TheoryTerm → Bool) : List TheoryTerm → List TheoryTerm → Bool
  | [], l2 => l2.isEmpty
  | a :: l, l2 =>
    match removeBy eq a l2 with
    | some l2' => permBy eq l l2'
    | none => false

/-- The lists are equal position by position, up to `eq`. -/
def allBy (eq : TheoryTerm → TheoryTerm → Bool) : List TheoryTerm → List TheoryTerm → Bool
  | [], [] => true
  | a :: l, b :: l' => eq a b && allBy eq l l'
  | _, _ => false

/-- **Equality of terms modulo the axioms of the symbols `S`**, to the depth `n`. -/
def Term.acEq (S : ACSyms) : Nat → TheoryTerm → TheoryTerm → Bool
  | 0, s, t => s == t
  | n + 1, s, t => s == t ||
    match s, t with
    | .app f as, .app g bs =>
      f == g &&
        (if f ∈ S.ac then
          permBy (Term.acEq S n) (Term.flatN f (n + 1) s) (Term.flatN f (n + 1) t)
        else if f ∈ S.c then
          as.length == 2 && (allBy (Term.acEq S n) as bs || allBy (Term.acEq S n) as bs.reverse)
        else allBy (Term.acEq S n) as bs)
    | _, _ => false

/-- The depth to which the checker compares terms modulo the axioms. -/
def eqvDepth : Nat := 64

/-- Terms equal modulo the axioms of `S` (to the depth `eqvDepth`); without AC and
    commutative symbols, equal terms. -/
def Term.eqv (S : ACSyms) (s t : TheoryTerm) : Bool :=
  s == t || (!(S.ac.isEmpty && S.c.isEmpty) && Term.acEq S eqvDepth s t)

/-- Facts with the same name and arguments equal modulo the axioms of `S`. -/
def Fact.eqv (S : ACSyms) (f g : Semantics.Fact TheoryTerm) : Bool :=
  f.name == g.name && f.persistent == g.persistent && allBy (Term.eqv S) f.args g.args

variable {FN PN : Type} [PubConst PN]

section Sound

variable {S : ACSyms} {AC : List Equation}

theorem Term.flatN_bin (f g : FunctionSymbolName) (n : Nat) (a b : TheoryTerm) :
    Term.flatN f (n + 1) (.app g [a, b]) =
      if g = f then Term.flatN f n a ++ Term.flatN f n b else [.app g [a, b]] := by
  simp [Term.flatN]

/-- A term that is not a nested application is its own list of arguments. -/
theorem Term.flatN_other (f : FunctionSymbolName) (n : Nat) (t : TheoryTerm)
    (h : ∀ a b, t ≠ .app f [a, b]) : Term.flatN f n t = [t] := by
  cases n with
  | zero => simp [Term.flatN]
  | succ n =>
    match t, h with
    | .app g [a, b], h =>
      rw [Term.flatN_bin, ite_eq_right]
      intro hg; subst hg; exact h a b rfl
    | .var _, _ => simp [Term.flatN]
    | .pub _, _ => simp [Term.flatN]
    | .app _ [], _ => simp [Term.flatN]
    | .app _ [_], _ => simp [Term.flatN]
    | .app _ (_ :: _ :: _ :: _), _ => simp [Term.flatN]

theorem Term.flatN_ne_nil (f : FunctionSymbolName) : ∀ (n : Nat) (t : TheoryTerm), Term.flatN f n t ≠ [] := by
  intro n
  induction n with
  | zero => intro t; simp [Term.flatN]
  | succ n ih =>
    intro t
    by_cases h : ∃ a b, t = .app f [a, b]
    · obtain ⟨a, b, rfl⟩ := h
      rw [Term.flatN_bin]
      simp [ih a]
    · rw [Term.flatN_other f _ t (fun a b hab => h ⟨a, b, hab⟩)]
      simp

/-- A term's instance is the nested application of the instances of its arguments. -/
theorem Term.eqE_flatN (h : ACAxioms S AC) {f : FunctionSymbolName} (hf : f ∈ S.ac)
    (ρ : Semantics.GSubst FN PN) : ∀ (n : Nat) (t : TheoryTerm),
      Semantics.EqE AC (foldAC f ((Term.flatN f n t).map (·.inst ρ))) (t.inst ρ) := by
  intro n
  induction n with
  | zero => intro t; simp only [Term.flatN, List.map_cons, List.map_nil, foldAC]; exact .refl _
  | succ n ih =>
    intro t
    by_cases ht : ∃ a b, t = .app f [a, b]
    · obtain ⟨a, b, rfl⟩ := ht
      rw [Term.flatN_bin]; simp only [ite_true, List.map_append]
      refine .trans (foldAC_append h hf (by simp [Term.flatN_ne_nil]) (by simp [Term.flatN_ne_nil])) ?_
      simp only [Term.inst_app, List.map_cons, List.map_nil]
      exact eqE_bin _ (ih a) (ih b)
    · rw [Term.flatN_other f _ t (fun a b hab => ht ⟨a, b, hab⟩)]
      simp only [List.map_cons, List.map_nil, foldAC]; exact .refl _

theorem removeBy_spec {eq : TheoryTerm → TheoryTerm → Bool} {a : TheoryTerm} :
    ∀ {l l' : List TheoryTerm}, removeBy eq a l = some l' → ∃ b, eq a b = true ∧ l.Perm (b :: l')
  | [], _, h => by simp [removeBy] at h
  | b :: l, l', h => by
    unfold removeBy at h
    split at h
    · rename_i hab
      cases h
      exact ⟨b, hab, .refl _⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      obtain ⟨c, hc, hp⟩ := removeBy_spec hr
      exact ⟨c, hc, (List.Perm.cons b hp).trans (List.Perm.swap c b r)⟩

theorem permBy_length {eq : TheoryTerm → TheoryTerm → Bool} :
    ∀ {l1 l2 : List TheoryTerm}, permBy eq l1 l2 = true → l1.length = l2.length
  | [], l2, h => by
    simp only [permBy, List.isEmpty_iff] at h
    simp [h]
  | a :: l, l2, h => by
    unfold permBy at h
    split at h
    · rename_i l2' hr
      obtain ⟨b, _, hp⟩ := removeBy_spec hr
      have := permBy_length h
      simp [hp.length_eq, this]
    · cases h

omit [PubConst PN] in
theorem foldAC_cons_congr (f : FunctionSymbolName) {a b : Msg FN PN} {l l' : List (Msg FN PN)}
    (hab : Semantics.EqE AC a b) (hl : Semantics.EqE AC (foldAC f l) (foldAC f l'))
    (hlen : l.length = l'.length) : Semantics.EqE AC (foldAC f (a :: l)) (foldAC f (b :: l')) := by
  match l, l', hlen with
  | [], [], _ => simpa [foldAC] using hab
  | x :: r, y :: r', _ => rw [foldAC_two, foldAC_two]; exact eqE_bin f hab hl

/-- Lists that are equal as multisets up to a relation that implies equality of instances
    modulo the axioms have nested applications equal modulo the axioms. -/
theorem permBy_fold (h : ACAxioms S AC) {f : FunctionSymbolName} (hf : f ∈ S.ac)
    (ρ : Semantics.GSubst FN PN) {eq : TheoryTerm → TheoryTerm → Bool}
    (heq : ∀ a b, eq a b = true → Semantics.EqE AC (a.inst ρ) (b.inst ρ)) :
    ∀ {l1 l2 : List TheoryTerm}, permBy eq l1 l2 = true →
      Semantics.EqE AC (foldAC f (l1.map (·.inst ρ))) (foldAC f (l2.map (·.inst ρ)))
  | [], l2, hp => by
    simp only [permBy, List.isEmpty_iff] at hp
    subst hp
    exact .refl _
  | a :: l, l2, hp => by
    unfold permBy at hp
    split at hp
    · rename_i l2' hr
      obtain ⟨b, hab, hperm⟩ := removeBy_spec hr
      have ih := permBy_fold h hf ρ heq hp
      have hlen := permBy_length hp
      have h1 : Semantics.EqE AC (foldAC f ((a :: l).map (·.inst ρ)))
          (foldAC f ((b :: l2').map (·.inst ρ))) := by
        simp only [List.map_cons]
        exact foldAC_cons_congr f (heq a b hab) ih (by simp [hlen])
      exact .trans h1 (foldAC_perm h hf (hperm.map _).symm)
    · cases hp

theorem allBy_app (f : FunctionSymbolName) (ρ : Semantics.GSubst FN PN)
    {eq : TheoryTerm → TheoryTerm → Bool}
    (heq : ∀ a b, eq a b = true → Semantics.EqE AC (a.inst ρ) (b.inst ρ)) :
    ∀ (pre : List (Msg FN PN)) {as bs : List TheoryTerm}, allBy eq as bs = true →
      Semantics.EqE AC (.app f (pre ++ as.map (·.inst ρ))) (.app f (pre ++ bs.map (·.inst ρ)))
  | pre, [], [], _ => .refl _
  | pre, a :: l, b :: l', hab => by
    simp only [allBy, Bool.and_eq_true] at hab
    have h1 : Semantics.EqE AC (.app f (pre ++ a.inst ρ :: l.map (·.inst ρ)))
        (.app f (pre ++ b.inst ρ :: l.map (·.inst ρ))) := .cong f pre _ (heq a b hab.1)
    have h2 := allBy_app f ρ heq (pre ++ [b.inst ρ]) hab.2
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h2
    simpa using h1.trans h2
  | pre, [], _ :: _, hab => by simp [allBy] at hab
  | pre, _ :: _, [], hab => by simp [allBy] at hab

theorem allBy_length {eq : TheoryTerm → TheoryTerm → Bool} :
    ∀ {as bs : List TheoryTerm}, allBy eq as bs = true → as.length = bs.length
  | [], [], _ => rfl
  | a :: l, b :: l', hab => by
    simp only [allBy, Bool.and_eq_true] at hab
    simp [allBy_length hab.2]
  | [], _ :: _, hab => by simp [allBy] at hab
  | _ :: _, [], hab => by simp [allBy] at hab

theorem len_two {α : Type} {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

/-- **Terms that compare equal have instances equal modulo the axioms.** -/
theorem Term.acEq_sound (h : ACAxioms S AC) (ρ : Semantics.GSubst FN PN) :
    ∀ (n : Nat) (s t : TheoryTerm), Term.acEq S n s t = true →
      Semantics.EqE AC (s.inst ρ) (t.inst ρ)
  | 0, s, t, hst => by
    simp only [Term.acEq, beq_iff_eq] at hst
    subst hst
    exact .refl _
  | n + 1, s, t, hst => by
    unfold Term.acEq at hst
    rcases Bool.or_eq_true_iff.1 hst with he | hm
    · simp only [beq_iff_eq] at he
      subst he
      exact .refl _
    · split at hm
      · rename_i f as g bs
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        obtain ⟨rfl, hm⟩ := hm
        have ih := Term.acEq_sound h ρ n
        split at hm
        · rename_i hf
          exact .trans (.symm (Term.eqE_flatN h hf ρ (n + 1) _))
            (.trans (permBy_fold h hf ρ ih hm) (Term.eqE_flatN h hf ρ (n + 1) _))
        · split at hm
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hm
            obtain ⟨hlen, hm⟩ := hm
            rcases hm with hm | hm
            · have := allBy_app f ρ ih [] hm
              simpa only [Term.inst_app, List.nil_append] using this
            · have hbl : bs.length = 2 := by
                have := allBy_length hm
                simpa [hlen] using this.symm
              obtain ⟨a1, a2, rfl⟩ := len_two hlen
              obtain ⟨b1, b2, rfl⟩ := len_two hbl
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
                allBy, Bool.and_eq_true, Bool.and_true] at hm
              simp only [Term.inst_app, List.map_cons, List.map_nil]
              exact .trans (eqE_bin f (ih _ _ hm.1) (ih _ _ hm.2)) (h.eqE_comm (.inr hc) _ _)
          · have := allBy_app f ρ ih [] hm
            simpa only [Term.inst_app, List.nil_append] using this
      · cases hm

theorem Term.eqv_sound (h : ACAxioms S AC) (ρ : Semantics.GSubst FN PN) {s t : TheoryTerm}
    (hst : Term.eqv S s t = true) : Semantics.EqE AC (s.inst ρ) (t.inst ρ) := by
  rcases Bool.or_eq_true_iff.1 hst with he | he
  · simp only [beq_iff_eq] at he; subst he; exact .refl _
  · exact Term.acEq_sound h ρ _ s t (Bool.and_eq_true_iff.1 he).2

theorem allBy_map_eq {α : Type} {eq : TheoryTerm → TheoryTerm → Bool} {F : TheoryTerm → α}
    (heq : ∀ a b, eq a b = true → F a = F b) :
    ∀ {as bs : List TheoryTerm}, allBy eq as bs = true → as.map F = bs.map F
  | [], [], _ => rfl
  | a :: l, b :: l', hab => by
    simp only [allBy, Bool.and_eq_true] at hab
    simp [heq a b hab.1, allBy_map_eq heq hab.2]
  | [], _ :: _, hab => by simp [allBy] at hab
  | _ :: _, [], hab => by simp [allBy] at hab

/-- **Facts that compare equal have the same instance by canonical representatives.** -/
theorem Fact.eqv_instC (h : ACAxioms S AC) (ρ : Semantics.GSubst FN PN)
    {f g : Semantics.Fact TheoryTerm} (hfg : Fact.eqv S f g = true) :
    f.instC S ρ = g.instC S ρ := by
  simp only [Fact.eqv, Bool.and_eq_true, beq_iff_eq] at hfg
  obtain ⟨⟨hn, hp⟩, ha⟩ := hfg
  simp only [Semantics.Fact.instC, hn, hp, Semantics.Fact.mk.injEq, true_and]
  exact allBy_map_eq (fun a b hab => cn_eq_of_eqE h (Term.eqv_sound h ρ hab)) ha

end Sound

/-! ## For a signature -/

/-- Lists of facts equal position by position, modulo the axioms of `S`. -/
def Facts.eqv (S : ACSyms) : List (Semantics.Fact TheoryTerm) → List (Semantics.Fact TheoryTerm) → Bool
  | [], [] => true
  | f :: l, g :: l' => Fact.eqv S f g && Facts.eqv S l l'
  | _, _ => false

theorem Facts.eqv_instC {S : ACSyms} {AC : List Equation} (h : ACAxioms S AC)
    (ρ : Semantics.GSubst FN PN) :
    ∀ {fs gs : List (Semantics.Fact TheoryTerm)}, Facts.eqv S fs gs = true →
      fs.map (·.instC S ρ) = gs.map (·.instC S ρ)
  | [], [], _ => rfl
  | f :: l, g :: l', hfg => by
    simp only [Facts.eqv, Bool.and_eq_true] at hfg
    simp [Fact.eqv_instC h ρ hfg.1, Facts.eqv_instC h ρ hfg.2]
  | [], _ :: _, hfg => by simp [Facts.eqv] at hfg
  | _ :: _, [], hfg => by simp [Facts.eqv] at hfg

/-- Atoms equal modulo the axioms of `S`: the same atom with terms that compare equal. -/
def GAtom.eqv (S : ACSyms) : GAtom → GAtom → Bool
  | .action fa i, .action fb j => i == j && Fact.eqv S fa fb
  | .eq s t, .eq s' t' => Term.eqv S s s' && Term.eqv S t t'
  | a, b => a == b

/-- Terms that compare equal modulo the axioms of a signature have instances equal modulo
    its equations. -/
theorem Term.eqv_sig (sig : Signature) (ρ : Semantics.GSubst FN PN) {s t : TheoryTerm}
    (h : Term.eqv (sigSyms sig) s t = true) : Semantics.EqE sig.equations (s.inst ρ) (t.inst ρ) :=
  eqE_mono (acEquations_sub sig) (Term.eqv_sound (sigAxioms sig) ρ h)

/-- Facts that compare equal modulo the axioms of a signature have the same instance in the
    semantics. -/
theorem Fact.eqv_inst (sig : Signature) (ρ : Semantics.GSubst FN PN)
    {f g : Semantics.Fact TheoryTerm} (h : Fact.eqv (sigSyms sig) f g = true) :
    f.inst sig.equations ρ = g.inst sig.equations ρ := by
  have h1 := Fact.eqv_instC (sigAxioms sig) ρ h
  have hc : ∀ fa : Semantics.Fact TheoryTerm,
      (fa.instC (sigSyms sig) ρ).cls sig.equations = fa.inst sig.equations ρ := fun fa => by
    simp [Semantics.Fact.cls, Semantics.Fact.instC, Semantics.Fact.inst, List.map_map, cls_cn_sig]
  rw [← hc f, ← hc g, h1]

/-- Atoms that compare equal modulo the axioms of a signature hold together. -/
theorem GAtom.eqv_sat {sig : Signature} {tr : Trace FN PN sig.equations} {θ : Valuation FN PN}
    {a b : GAtom} (h : GAtom.eqv (sigSyms sig) a b = true) (ha : Sat sig tr θ a.toFormula) :
    Sat sig tr θ b.toFormula := by
  cases a with
  | action fa i =>
    cases b with
    | action fb j =>
      simp only [GAtom.eqv, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hf⟩ := h
      simp only [GAtom.toFormula, Sat] at ha ⊢
      rw [← Fact.eqv_inst sig θ.msg hf]; exact ha
    | _ => simp [GAtom.eqv] at h
  | eq s t =>
    cases b with
    | eq s' t' =>
      simp only [GAtom.eqv, Bool.and_eq_true] at h
      simp only [GAtom.toFormula, Sat] at ha ⊢
      exact .trans (.symm (Term.eqv_sig sig θ.msg h.1)) (.trans ha (Term.eqv_sig sig θ.msg h.2))
    | _ => simp [GAtom.eqv] at h
  | less i j =>
    have : GAtom.less i j = b := by cases b <;> exact eq_of_beq h
    subst this; exact ha
  | subterm s t =>
    have : GAtom.subterm s t = b := by cases b <;> exact eq_of_beq h
    subst this; exact ha
  | teq i j =>
    have : GAtom.teq i j = b := by cases b <;> exact eq_of_beq h
    subst this; exact ha

end Tamarin.Cert
