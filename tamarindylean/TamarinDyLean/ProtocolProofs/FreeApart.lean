import TamarinDyLean.ProtocolProofs.FreeMessages

/-! Two messages are distinct modulo the equations when their skeletons of free constructors
differ: either at a free subterm on both sides, or at the head symbols. Subterms with equations,
such as Diffie–Hellman powers, may occur elsewhere in both messages. -/

namespace TamarinDyLean

open DY Tamarin Tamarin.Semantics

variable [Bytes.Def] [Bytes.Has AppF]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature}
set_option linter.unusedSectionVars false

mutual
  /-- A decidable certificate that two ground messages differ in their free skeleton. -/
  def freeApart (sig : Signature) : M → M → Bool
    | .app f xs, .app g ys =>
      (freeSym sig f && freeSym sig g && sig.hasSym f xs.length && sig.hasSym g ys.length &&
        (f != g || freeApartList sig xs ys)) ||
      (freeMessage sig (.app f xs) && freeMessage sig (.app g ys) && !decide ((.app f xs : M) = .app g ys))
    | a, b => freeMessage sig a && freeMessage sig b && !decide (a = b)
  def freeApartList (sig : Signature) : List M → List M → Bool
    | x :: xs, y :: ys => freeApart sig x y || freeApartList sig xs ys
    | _, _ => false
end

private theorem free_ne (hs : SigOK sig) (hn : sig.nat = false) {a b : M}
    (ha : freeMessage sig a = true) (hb : freeMessage sig b = true) (ne : a ≠ b) :
    vl sig id a ≠ vl sig id b := by
  intro same
  apply ne
  apply Term.embed_inj hs.bytes.embedding
  have va := vl_free_message' hs hn a ha
  have vb := vl_free_message' hs hn b hb
  rw [← va, ← vb]
  exact same
where
  vl_free_message' (hs : SigOK sig) (hn : sig.nat = false) (t : M) (h : freeMessage sig t = true) :
      vl sig id t = t.embed fv pv := by
    induction t using Msg.ind with
    | hpub p => rw [vl_pub, pvOf_of_not_nat hn, Term.embed]
    | hfresh k => rw [vl_fresh, Term.embed]; rfl
    | happ f xs ih =>
      simp only [freeMessage, Bool.and_eq_true] at h
      rw [vl_app hs.natsyms h.1.2, app_of_freeSym sig h.1.1, Term.embed]
      exact congrArg (node f) (List.map_congr_left fun a ha => ih a ha (freeMessages_mem' h.2 a ha))
  freeMessages_mem' {xs : List M} (h : freeMessages sig xs = true) :
      ∀ x ∈ xs, freeMessage sig x = true := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [freeMessages, Bool.and_eq_true] at h
      exact List.forall_mem_cons.mpr ⟨h.1, ih h.2⟩

private theorem base_ne (hs : SigOK sig) (hn : sig.nat = false) {a b : M}
    (h : (freeMessage sig a && freeMessage sig b && !decide (a = b)) = true) :
    vl sig id a ≠ vl sig id b := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact free_ne hs hn h.1.1 h.1.2 h.2

theorem vl_ne_of_freeApart (hs : SigOK sig) (hn : sig.nat = false) :
    ∀ (a b : M), freeApart sig a b = true → vl sig id a ≠ vl sig id b := by
  intro a
  induction a using Msg.ind with
  | hpub p => intro b h; cases b <;> exact base_ne hs hn (by simpa [freeApart] using h)
  | hfresh k => intro b h; cases b <;> exact base_ne hs hn (by simpa [freeApart] using h)
  | happ f xs ih =>
    intro b h
    cases b with
    | fresh k => exact base_ne hs hn (by simpa [freeApart] using h)
    | pub p => exact base_ne hs hn (by simpa [freeApart] using h)
    | var v => exact nomatch v
    | app g ys =>
      simp only [freeApart, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨hf, hg⟩, hx⟩, hy⟩, diff⟩ | base
      · intro same
        rw [vl_app hs.natsyms hx, vl_app hs.natsyms hy, app_of_freeSym sig hf, app_of_freeSym sig hg] at same
        obtain ⟨fg, args⟩ := node_inj same
        rcases diff with diff | diff
        · simp only [bne_iff_ne, ne_eq] at diff
          exact diff fg
        · clear same hx hy
          induction xs generalizing ys with
          | nil => cases ys <;> simp [freeApartList] at diff
          | cons x xs ihx =>
            cases ys with
            | nil => simp [freeApartList] at diff
            | cons y ys =>
              simp only [List.map_cons, List.cons.injEq] at args
              simp only [freeApartList, Bool.or_eq_true] at diff
              rcases diff with d | d
              · exact ih x (.head _) y d args.1
              · exact ihx (fun z hz => ih z (.tail _ hz)) ys args.2 d
      · exact base_ne hs hn (by simpa only [Bool.and_eq_true] using base)

/-- Distinct free skeletons give distinct classes. -/
theorem cls_ne_of_freeApart (hs : SigOK sig) (hn : sig.nat = false) {a b : M}
    (h : freeApart sig a b = true) : a.cls sig.equations ≠ b.cls sig.equations :=
  fun e => vl_ne_of_freeApart hs hn a b h (hs.respects inj_id e)

end TamarinDyLean
