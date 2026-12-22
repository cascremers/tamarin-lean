import TamarinDyLean.ProtocolProofs.GroundExclusion
import TamarinDyLean.ProtocolProofs.TupleTags

namespace Tamarin.Semantics.GroundExecution

/-- Partial ground arguments of a trace event. A wildcard can stand for any
message class, including the value of an existentially quantified variable. -/
inductive GroundPattern where
  | any
  | fixed (value : Message)
  | pair (left right : GroundPattern)

namespace GroundPattern

def separates (sig : Signature) : GroundPattern → Message → Bool
  | .any, _ => false
  | .fixed x, t => TamarinDyLean.freeMessage sig x && TamarinDyLean.freeMessage sig t && x != t
  | .pair p q, x => match x with
    | .app "pair" [a,b] => p.separates sig a || q.separates sig b
    | _ => false

noncomputable def Holds {E : List Equation} : GroundPattern → MsgE FV PV E → Prop
  | .any, _ => True
  | .fixed x, t => Msg.cls E x = t
  | .pair p q, t => p.Holds (MsgE.applySym "fst" [t]) ∧ q.Holds (MsgE.applySym "snd" [t])

open DY
variable [Bytes.Def] [Bytes.Has AppF]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

private theorem excludes {sig : Signature} (ok : TamarinDyLean.SigOK sig) (hn : sig.nat = false)
    (fstEq : Signature.pairing.rules[0] ∈ sig.equations) (sndEq : Signature.pairing.rules[1] ∈ sig.equations)
    (p : GroundPattern) (x : Message) (apart : p.separates sig x = true) :
    ¬ p.Holds (Msg.cls sig.equations x) := by
  induction p generalizing x with
  | any => contradiction
  | fixed y =>
    intro h
    obtain ⟨⟨hy,hx⟩,hne⟩ := Bool.and_eq_true_iff.mp apart |>.imp_left Bool.and_eq_true_iff.mp
    exact (bne_iff_ne.mp hne) (TamarinDyLean.freeMessage_injective ok hn hy hx h)
  | pair l r il ir =>
    simp only [separates] at apart
    split at apart
    next a b =>
      intro ⟨hl,hr⟩
      rw [TupleTags.left_pair fstEq] at hl
      rw [TupleTags.right_pair sndEq] at hr
      rcases Bool.or_eq_true_iff.mp apart with h | h
      · exact il _ h hl
      · exact ir _ h hr
    next => contradiction

def separatesArgs (sig : Signature) : List GroundPattern → List Message → Bool
  | [], [] => false
  | p :: ps, x :: xs => p.separates sig x || separatesArgs sig ps xs
  | _, _ => true

noncomputable def HoldsArgs {E : List Equation} : List GroundPattern → List (MsgE FV PV E) → Prop
  | [], [] => True
  | p :: ps, x :: xs => p.Holds x ∧ HoldsArgs ps xs
  | _, _ => False

theorem absent {T : Theory} (ok : TamarinDyLean.SigOK T.sig) (hn : T.sig.nat = false)
    (fstEq : Signature.pairing.rules[0] ∈ T.sig.equations) (sndEq : Signature.pairing.rules[1] ∈ T.sig.equations)
    (steps : List (Application T)) (name : String) (ps : List GroundPattern)
    (checked : (arguments steps name).all (separatesArgs T.sig ps) = true)
    {args t} (shape : HoldsArgs ps args) :
    ¬ (actionsTrace steps).actionOccursAt ⟨name,false,args⟩ t := by
  intro seen
  obtain ⟨xs,mem,same⟩ := arguments_of_occurs seen
  have apart := List.all_eq_true.mp checked xs mem
  change xs.map (Msg.cls T.sig.equations) = args at same
  rw [← same] at shape
  clear same mem seen checked
  induction ps generalizing xs with
  | nil => cases xs <;> contradiction
  | cons p ps ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rcases Bool.or_eq_true_iff.mp apart with first | rest
      · exact excludes ok hn fstEq sndEq p x first shape.1
      · exact ih _ shape.2 rest

end GroundPattern
end Tamarin.Semantics.GroundExecution
