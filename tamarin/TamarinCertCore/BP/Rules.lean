/-
  Bilinear operations use the same product cancellations as Diffie–Hellman.
  Project the exponent triples out of the checked DH table. A missing output
  scalar denotes total cancellation. For two acquired points the inputs are
  symmetric, so only one orientation of each distinct row is needed.
-/
import TamarinCertCore.DH.Table

set_option autoImplicit false

namespace Tamarin.Cert.BP
open Tamarin.Semantics Tamarin.Cert.DH

/-- Two scalars and the scalar left after cancelling them. -/
structure Scalars where
  left : TheoryTerm
  right : TheoryTerm
  out : Option TheoryTerm

/-- Forget the base of a power, keeping its exponent. -/
def scalarsOf : NRule → Option Scalars
  | ⟨.destr "_exp", ⟨_, [⟨"KD", true, [.app "exp" [_, a]]⟩, ⟨"KU", true, [b]⟩], [],
        [⟨"KD", true, [.app "exp" [_, c]]⟩]⟩⟩ => some ⟨a, b, some c⟩
  | ⟨.destr "_exp", ⟨_, [⟨"KD", true, [.app "exp" [_, a]]⟩, ⟨"KU", true, [b]⟩], [],
        [⟨"KD", true, [.var _]⟩]⟩⟩ => some ⟨a, b, none⟩
  | _ => none

def scalarRows : List Scalars := dhTable.filterMap scalarsOf

def Scalars.orient (t : Scalars) (reverse : Bool) : Scalars :=
  if reverse then ⟨t.right, t.left, t.out⟩ else t

/-- Representatives in Tamarin's d_em order. Each entry is a zero-based
    d_exp index and whether to interchange the scalars. The coverage proof
    in BP.Cover checks this reduction modulo AC and renaming. -/
def pairRows : List Scalars :=
  let choices : List (Nat × Bool) := [
    (0,true), (1,false), (3,true), (4,false), (5,false), (6,false),
    (10,false), (12,false), (13,false), (16,true), (18,true), (19,false),
    (21,true), (22,false), (24,false), (27,true), (28,false), (30,true),
    (31,false), (33,false), (35,true), (37,true), (39,true), (40,false),
    (43,true), (44,true)]
  choices.filterMap fun (i, rev) => scalarRows[i]?.map (·.orient rev)

def P : Var := ⟨"P", .msg⟩
def Q : Var := ⟨"Q", .msg⟩
def point (s p : TheoryTerm) : TheoryTerm := .app "pmult" [s, p]
def pairing (p q : TheoryTerm) : TheoryTerm := .app "em" [p, q]

/-- Scaling an acquired point. -/
def scaleRow (t : Scalars) : NRule :=
  row (.destr "_pmult") "d_pmult" [kd (point t.left (.var P)), ku t.right] []
    [kd (match t.out with | none => .var P | some u => point u (.var P))]

/-- Pairing two acquired points. -/
def pairRow (t : Scalars) : NRule :=
  let base := pairing (.var P) (.var Q)
  row (.destr "_em") "d_em" [kd (point t.left (.var P)), kd (point t.right (.var Q))] []
    [kd (match t.out with | none => base | some u => ex base u)]

/-- Pairing an acquired point with a known point that is not scaled. -/
def mixedRow : NRule :=
  row (.destr "_em") "d_em" [kd (point (v 0) (.var P)), ku (.var Q)] []
    [kd (ex (pairing (.var Q) (.var P)) (v 0))]

def rules (sig : Signature) : List NRule :=
  if sig.dh && sig.bp then mixedRow :: (scalarRows.map scaleRow ++ pairRows.map pairRow) else []

theorem mem_rules {sig : Signature} {r : NRule} (hr : r ∈ rules sig) :
    r = mixedRow ∨ (∃ t ∈ scalarRows, r = scaleRow t) ∨ (∃ t ∈ pairRows, r = pairRow t) := by
  unfold rules at hr
  split at hr
  · simpa only [List.mem_cons, List.mem_append, List.mem_map, eq_comm] using hr
  · cases hr
end Tamarin.Cert.BP
