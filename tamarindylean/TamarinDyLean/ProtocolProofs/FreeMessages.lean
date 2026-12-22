import TamarinDyLean.Replay.Eval
import TamarinDyLean.Correspondence.Values

namespace TamarinDyLean

open DY Tamarin Tamarin.Semantics

variable [Bytes.Def] [Bytes.Has AppF]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature}

mutual
  /-- A ground term built entirely from names and declared free constructors. -/
  def freeMessage (sig : Signature) : M → Bool
    | .fresh _ | .pub _ => true
    | .var v => nomatch v
    | .app f xs => freeSym sig f && sig.hasSym f xs.length && freeMessages sig xs
  def freeMessages (sig : Signature) : List M → Bool
    | [] => true
    | x :: xs => freeMessage sig x && freeMessages sig xs
end

private theorem freeMessages_mem {xs : List M} (h : freeMessages sig xs = true) :
    ∀ x ∈ xs, freeMessage sig x = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [freeMessages, Bool.and_eq_true] at h
    exact List.forall_mem_cons.mpr ⟨h.1, ih h.2⟩

private theorem vl_free_message (hs : SigOK sig) (hn : sig.nat = false) :
    ∀ (t : M), freeMessage sig t = true → vl sig id t = t.embed fv pv := by
  intro t
  induction t using Msg.ind with
  | hpub p => intro _; rw [vl_pub, pvOf_of_not_nat hn, Term.embed]
  | hfresh k => intro _; rw [vl_fresh, Term.embed]; rfl
  | happ f xs ih =>
    intro h
    simp only [freeMessage, Bool.and_eq_true] at h
    rw [vl_app hs.natsyms h.1.2, app_of_freeSym sig h.1.1, Term.embed]
    exact congrArg (node f) (List.map_congr_left fun a ha => ih a ha (freeMessages_mem h.2 a ha))

/-- Structural comparison suffices for free ground messages, even when other
symbols of the signature have equations. -/
theorem freeMessage_injective (hs : SigOK sig) (hn : sig.nat = false) {a b : M}
    (ha : freeMessage sig a = true) (hb : freeMessage sig b = true)
    (h : a.cls sig.equations = b.cls sig.equations) : a = b := by
  apply Term.embed_inj hs.bytes.embedding
  rw [← vl_free_message hs hn a ha, ← vl_free_message hs hn b hb]
  exact hs.respects inj_id h

/-- Decompose two equal applications of a free symbol into equal argument classes. -/
theorem free_app_arguments (hs : SigOK sig) {f : String} (hf : freeSym sig f = true)
    {xs ys : List M} (hx : sig.hasSym f xs.length = true) (hy : sig.hasSym f ys.length = true)
    (bx : ∀ x ∈ xs, x.Built sig) (by' : ∀ y ∈ ys, y.Built sig)
    (eq : (Msg.cls sig.equations (.app f xs : M)) = Msg.cls sig.equations (.app f ys)) :
    xs.map (Msg.cls sig.equations) = ys.map (Msg.cls sig.equations) := by
  have v := hs.respects inj_id eq
  rw [vl_app hs.natsyms hx, vl_app hs.natsyms hy, app_of_freeSym sig hf, app_of_freeSym sig hf] at v
  have args := (node_inj v).2
  clear eq v hx hy
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at args
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at args ⊢
      exact ⟨hs.decides inj_id (bx _ (.head _)) (by' _ (.head _)) args.1,
        ih (fun z hz => bx z (.tail _ hz)) (fun z hz => by' z (.tail _ hz)) args.2⟩

/-- Follow one constructor argument without making assumptions about its siblings. -/
theorem free_arg_value (hs : SigOK sig) {f : String} (hf : freeSym sig f = true)
    {xs ys : List M} (hx : sig.hasSym f xs.length = true) (hy : sig.hasSym f ys.length = true)
    (same : vl sig id (.app f xs) = vl sig id (.app f ys)) (i : Nat)
    {a b : M} (ha : xs[i]? = some a) (hb : ys[i]? = some b) :
    vl sig id a = vl sig id b := by
  rw [vl_app hs.natsyms hx, vl_app hs.natsyms hy, app_of_freeSym sig hf, app_of_freeSym sig hf] at same
  have eq := congrArg (fun l : List Bytes => l[i]?) (node_inj same).2
  simpa only [List.getElem?_map, ha, hb, Option.map_some, Option.some.injEq] using eq

end TamarinDyLean
