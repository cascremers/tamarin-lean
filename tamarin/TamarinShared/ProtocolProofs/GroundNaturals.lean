import TamarinShared.ProtocolProofs.GroundBindings

namespace Tamarin.Semantics.GroundExecution

/-- A natural-sort binding consists of at least one unit. The input counts
the additional units in its canonical left-associated representative. -/
def naturalOffset : Nat → Message
  | 0 => .app BuiltinConstant.natOne []
  | n+1 => .app BuiltinConstant.natPlus [naturalOffset n,.app BuiltinConstant.natOne []]

theorem naturalOffset_sorted (n : Nat) : (naturalOffset n).IsNat := by
  induction n with
  | zero => exact .one
  | succ n ih => exact .plus ih .one

def Value.natural {sig : Signature} (hn : sig.nat = true) (offset : Nat) : Value sig :=
  ⟨naturalOffset offset, .nat _ hn (naturalOffset_sorted offset)⟩

def GroundBindings.withNaturals {sig : Signature} (b : GroundBindings sig)
    (offsets : List (String × Nat)) (x : Var) : Message :=
  if x.sort = .nat then naturalOffset ((offsets.lookup x.name).getD 0) else b.subst x

theorem GroundBindings.withNaturals_sorted {sig : Signature} (b : GroundBindings sig)
    (offsets : List (String × Nat)) : GSubst.RespectsSorts (b.withNaturals offsets) sig := by
  intro x
  by_cases hn : x.sort = .nat
  · rw [withNaturals,if_pos hn,hn]
    exact naturalOffset_sorted _
  · rw [withNaturals,if_neg hn]
    exact b.sorted x

def GroundBindings.naturalStep (T : Theory) (k : Nat) (hk : k < T.rules.length)
    (offsets : List (String × Nat)) (b : GroundBindings T.sig) : Application T :=
  protocol T k hk (b.withNaturals offsets) (b.withNaturals_sorted offsets)

end Tamarin.Semantics.GroundExecution
