import TamarinDyLean.Correspondence.Values

namespace TamarinDyLean
open DY Tamarin Tamarin.Semantics

variable [Bytes.Def] [Bytes.Has AppF]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature}

/-- A sum of two positive natural messages is distinct from the unit numeral
in the message quotient, including signatures with other equations. -/
theorem natural_sum_ne_one (hs : SigOK sig) (enabled : sig.nat = true)
    {x y : M} (hx : x.IsNat) (hy : y.IsNat) :
    Msg.cls sig.equations (.app "%+" [x,y]) ≠ Msg.cls sig.equations (.app "%1" [] : M) := by
  intro same
  have values := hs.respects inj_id same
  obtain ⟨a,ha,va⟩ := (hx.ren (ν := id)).valN enabled fv (pvOf sig)
  obtain ⟨b,hb,vb⟩ := (hy.ren (ν := id)).valN enabled fv (pvOf sig)
  simp only [vl, ren, mval, Term.mapAtoms, Term.valN, List.map_cons, List.map_nil] at values
  rw [appV_tplus enabled, appV_natOne enabled] at values
  change natAdd ((ren id x).valN sig fv (pvOf sig)) ((ren id y).valN sig fv (pvOf sig)) = natVal 1 at values
  rw [va, vb, natAdd_natVal ha hb] at values
  have sum := natVal_inj values
  omega

/-- Read a counter from a message class. The value outside the natural sort
is irrelevant to the successor law. -/
noncomputable def counterValue (hs : SigOK sig) : MsgE FV PV sig.equations → Nat :=
  Quotient.lift (fun x => (natOf? (vl sig id x)).getD 0)
    (fun _ _ h => congrArg (fun b => (natOf? b).getD 0) (hs.respects inj_id (Msg.cls_eq_iff.mpr h)))

theorem counterValue_succ (hs : SigOK sig) (enabled : sig.nat = true)
    {x : M} (hx : x.IsNat) :
    counterValue hs (Msg.cls sig.equations (.app "%+" [x,.app "%1" []])) =
      counterValue hs (Msg.cls sig.equations x) + 1 := by
  change (natOf? (vl sig id (.app "%+" [x,.app "%1" []]))).getD 0 = (natOf? (vl sig id x)).getD 0 + 1
  obtain ⟨a,ha,va⟩ := (hx.ren (ν := id)).valN enabled fv (pvOf sig)
  simp only [vl, ren, mval, Term.mapAtoms, Term.valN, List.map_cons, List.map_nil]
  rw [appV_tplus enabled, appV_natOne enabled]
  change (natOf? (natAdd ((ren id x).valN sig fv (pvOf sig)) (natVal 1))).getD 0 =
    (natOf? ((ren id x).valN sig fv (pvOf sig))).getD 0 + 1
  rw [va,natAdd_natVal ha (by decide),natOf?_natVal (by omega),natOf?_natVal ha]
  rfl

end TamarinDyLean
