import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace TamarinDyLean
open DY Tamarin Tamarin.Semantics

variable [Bytes.Def] [Bytes.Has AppF]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature}

/-- Equality of free applications identifies their outer symbols and their
argument values, even when arguments use nontrivial source equations. -/
theorem free_application_fields (hs : SigOK sig) {f g : String} {xs ys : List M}
    (freeF : freeSym sig f = true) (freeG : freeSym sig g = true)
    (declF : sig.hasSym f xs.length = true) (declG : sig.hasSym g ys.length = true)
    (same : Msg.cls sig.equations (.app f xs) = Msg.cls sig.equations (.app g ys)) :
    f = g ∧ xs.map (vl sig id) = ys.map (vl sig id) := by
  have values := hs.respects inj_id same
  rw [vl_app hs.natsyms declF, vl_app hs.natsyms declG, app_of_freeSym sig freeF,
    app_of_freeSym sig freeG] at values
  exact node_inj values

theorem free_application_argument (hs : SigOK sig) {f : String} {xs ys : List M}
    (free : freeSym sig f = true)
    (declX : sig.hasSym f xs.length = true) (declY : sig.hasSym f ys.length = true)
    (same : Msg.cls sig.equations (.app f xs) = Msg.cls sig.equations (.app f ys))
    (index : Nat) {a b : M} (left : xs[index]? = some a) (right : ys[index]? = some b)
    (builtA : a.Built sig) (builtB : b.Built sig) : a.cls sig.equations = b.cls sig.equations := by
  have fields := (free_application_fields hs free free declX declY same).2
  have values := congrArg (fun vs => vs[index]?) fields
  simp only [List.getElem?_map,left,right,Option.map_some,Option.some.injEq] at values
  exact (vl_eq_iff hs inj_id builtA builtB).mp values

end TamarinDyLean
