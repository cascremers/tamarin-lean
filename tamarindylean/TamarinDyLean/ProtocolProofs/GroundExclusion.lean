import TamarinDyLean.ProtocolProofs.FreeMessages
import TamarinDyLean.ProtocolProofs.GroundRows

namespace Tamarin.Semantics.GroundExecution

/-- Two lists have a position occupied by distinct ground constructor terms. -/
def separatedArgs (sig : Signature) : List Message → List Message → Bool
  | [], [] => false
  | a :: xs, b :: ys =>
    (TamarinDyLean.freeMessage sig a && TamarinDyLean.freeMessage sig b && a != b) ||
      separatedArgs sig xs ys
  | _, _ => true

open DY
variable [Bytes.Def] [Bytes.Has AppF]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

theorem separatedArgs_sound {sig : Signature} (ok : TamarinDyLean.SigOK sig) (hn : sig.nat = false)
    (xs ys : List Message) (diff : separatedArgs sig xs ys = true) :
    xs.map (Msg.cls sig.equations) ≠ ys.map (Msg.cls sig.equations) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [separatedArgs]
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      intro eq
      obtain ⟨head,tail⟩ := List.cons.inj eq
      rcases Bool.or_eq_true_iff.mp diff with first | rest
      · simp only [Bool.and_eq_true,bne_iff_ne] at first
        exact first.2 (TamarinDyLean.freeMessage_injective ok hn first.1.1 first.1.2 head)
      · exact ih _ rest tail

/-- Rule out a concrete event at every time of a finite trace using only
positions whose messages compare soundly in the source signature. -/
theorem absentArgs {T : Theory} (ok : TamarinDyLean.SigOK T.sig) (hn : T.sig.nat = false)
    (steps : List (Application T)) (name : String) (args : List Message)
    (checked : (arguments steps name).all (fun xs => separatedArgs T.sig xs args) = true)
    {t : Rat} : ¬ (actionsTrace steps).actionOccursAt ⟨name,false,args.map (Msg.cls T.sig.equations)⟩ t := by
  intro seen
  obtain ⟨xs,mem,same⟩ := arguments_of_occurs seen
  exact separatedArgs_sound ok hn xs args (List.all_eq_true.mp checked xs mem) same

end Tamarin.Semantics.GroundExecution
