/-
  Tamarin's cached intruder rules for Diffie-Hellman, as data.

  Tamarin computes the attacker's rules for `diffie-hellman` once (`dhIntruderRules`,
  `variantsIntruder` and `minimizeIntruderRules` of `Theory/Tools/IntruderRules.hs`) and both
  provers read the result from `data/intruder_variants_dh.spthy`: 51 rules, the constructions
  `c_exp`, `c_inv`, `c_one`, `c_DH_neutral`, `c_mult`, 45 rules `d_exp` (the variants of
  `[ !KD(x0), !KU(x1) ] --> [ !KD(x0^x1) ]`, minimised) and `d_inv`
  (`[ !KD(inv(x)) ] --> [ !KD(x) ]`).

  `dhTable` is that file, rule by rule and in its order. The block between `BEGIN` and `END`
  is the output of `scripts/dh_table.py`, which parses the file; `python3 scripts/dh_table.py
  --check` compares the two, so the constant is the file and was not copied by hand. The
  notation (`v`, `ex`, `iv`, `ml`, `k`, `ku`, `kd`, `row`) is defined below; the script
  writes each rule's reference from its name. A product, which
  Tamarin prints flattened (`x.2*x.3*inv(x.4)`), is nested to the right; the rules are used
  modulo the axioms (`NRule.instC`), where every nesting is the same.

  A rule `c_f` has the reference `.constr f` and a rule `d_f` the reference `.destr "_f"`,
  Tamarin's `IntrInfo (DestrRule "_f" …)` (`isDExpRule` is `DestrRule "_exp"`). All 45 rules
  `d_exp` share their name and reference, as in Tamarin; a certificate names one by its row.
-/
import TamarinCertCore.Deduction

set_option autoImplicit false

namespace Tamarin.Cert.DH

open Tamarin.Semantics

/-- The message variable `x.n` of the table, `x` for `n = 0`. -/
def v (n : Nat) : TheoryTerm := .var ⟨if n = 0 then "x" else s!"x.{n}", .msg⟩
/-- `a^b`. -/
def ex (a b : TheoryTerm) : TheoryTerm := .app "exp" [a, b]
/-- `inv(a)`. -/
def iv (a : TheoryTerm) : TheoryTerm := .app "inv" [a]
/-- A constant or an application. -/
def k (f : FunctionSymbolName) (args : List TheoryTerm) : TheoryTerm := .app f args
/-- The product of the factors, nested to the right (`a*b*c` is `a*(b*c)`). -/
def ml : List TheoryTerm → TheoryTerm
  | [] => .app BuiltinConstant.dhOne []
  | [a] => a
  | a :: r => .app "mult" [a, ml r]
/-- `!KU(t)`; as an action, `KU(t)` (`row`). -/
def ku (t : TheoryTerm) : Semantics.Fact TheoryTerm := kuFact t
/-- `!KD(t)`. -/
def kd (t : TheoryTerm) : Semantics.Fact TheoryTerm := kdFact t

/-- A rule of the table: its reference, its name, premises, actions (non-persistent: Tamarin
    prints the action `KU(t)` of a construction as `!KU(t)`) and conclusions. -/
def row (ref : RuleRef) (name : String) (prems acts concs : List (Semantics.Fact TheoryTerm)) :
    NRule :=
  ⟨ref, ⟨name, prems, acts.map (fun f => { f with persistent := false }), concs⟩⟩

/-- **Tamarin's cached Diffie-Hellman intruder rules** (`data/intruder_variants_dh.spthy`), in
    the order of the file. -/
def dhTable : List NRule := [
-- BEGIN dh_table.py
  row (.constr "exp") "c_exp" [ku (v 0), ku (v 1)] [ku (ex (v 0) (v 1))] [ku (ex (v 0) (v 1))],
  row (.constr "inv") "c_inv" [ku (v 0)] [ku (iv (v 0))] [ku (iv (v 0))],
  row (.constr "one") "c_one" [] [ku (k "one" [])] [ku (k "one" [])],
  row (.constr "DH_neutral") "c_DH_neutral" [] [ku (k "DH_neutral" [])] [ku (k "DH_neutral" [])],
  row (.constr "mult") "c_mult" [ku (v 0), ku (v 1)] [ku (ml [(v 0), (v 1)])] [ku (ml [(v 0), (v 1)])],
  row (.destr "_exp") "d_exp" [kd (ex (v 2) (v 3)), ku (v 1)] [] [kd (ex (v 2) (ml [(v 1), (v 3)]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 3) (v 2)), ku (iv (v 2))] [] [kd (v 3)],
  row (.destr "_exp") "d_exp" [kd (ex (v 3) (iv (v 2))), ku (v 2)] [] [kd (v 3)],
  row (.destr "_exp") "d_exp" [kd (ex (v 3) (iv (v 4))), ku (iv (v 2))] [] [kd (ex (v 3) (iv (ml [(v 2), (v 4)])))],
  row (.destr "_exp") "d_exp" [kd (ex (v 2) (v 3)), ku (iv (ml [(v 3), (v 4)]))] [] [kd (ex (v 2) (iv (v 4)))],
  row (.destr "_exp") "d_exp" [kd (ex (v 2) (v 3)), ku (ml [(v 4), (iv (v 3))])] [] [kd (ex (v 2) (v 4))],
  row (.destr "_exp") "d_exp" [kd (ex (v 4) (iv (v 2))), ku (ml [(v 2), (v 3)])] [] [kd (ex (v 4) (v 3))],
  row (.destr "_exp") "d_exp" [kd (ex (v 3) (iv (ml [(v 2), (v 4)]))), ku (v 2)] [] [kd (ex (v 3) (iv (v 4)))],
  row (.destr "_exp") "d_exp" [kd (ex (v 3) (ml [(v 2), (v 4)])), ku (iv (v 2))] [] [kd (ex (v 3) (v 4))],
  row (.destr "_exp") "d_exp" [kd (ex (v 3) (ml [(v 4), (iv (v 2))])), ku (v 2)] [] [kd (ex (v 3) (v 4))],
  row (.destr "_exp") "d_exp" [kd (ex (v 2) (iv (v 3))), ku (ml [(v 4), (iv (v 5))])] [] [kd (ex (v 2) (ml [(v 4), (iv (ml [(v 3), (v 5)]))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 3) (ml [(v 4), (iv (v 5))])), ku (iv (v 2))] [] [kd (ex (v 3) (ml [(v 4), (iv (ml [(v 2), (v 5)]))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 2) (v 3)), ku (ml [(v 4), (iv (ml [(v 3), (v 5)]))])] [] [kd (ex (v 2) (ml [(v 4), (iv (v 5))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 4) (iv (ml [(v 2), (v 5)]))), ku (ml [(v 2), (v 3)])] [] [kd (ex (v 4) (ml [(v 3), (iv (v 5))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 4) (ml [(v 3), (v 5)])), ku (ml [(v 2), (iv (v 3))])] [] [kd (ex (v 4) (ml [(v 2), (v 5)]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 4) (ml [(v 3), (v 5)])), ku (iv (ml [(v 2), (v 3)]))] [] [kd (ex (v 4) (ml [(v 5), (iv (v 2))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 4) (ml [(v 5), (iv (v 2))])), ku (ml [(v 2), (v 3)])] [] [kd (ex (v 4) (ml [(v 3), (v 5)]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 3) (ml [(v 4), (iv (ml [(v 2), (v 5)]))])), ku (v 2)] [] [kd (ex (v 3) (ml [(v 4), (iv (v 5))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 4) (ml [(v 5), (iv (v 6))])), ku (ml [(v 2), (iv (v 3))])] [] [kd (ex (v 4) (ml [(v 2), (v 5), (iv (ml [(v 3), (v 6)]))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 4) (ml [(v 3), (iv (v 2))])), ku (ml [(v 2), (iv (v 3))])] [] [kd (v 4)],
  row (.destr "_exp") "d_exp" [kd (ex (v 4) (iv (ml [(v 2), (v 5)]))), ku (ml [(v 2), (iv (v 3))])] [] [kd (ex (v 4) (iv (ml [(v 3), (v 5)])))],
  row (.destr "_exp") "d_exp" [kd (ex (v 4) (ml [(v 3), (iv (v 5))])), ku (iv (ml [(v 2), (v 3)]))] [] [kd (ex (v 4) (iv (ml [(v 2), (v 5)])))],
  row (.destr "_exp") "d_exp" [kd (ex (v 2) (ml [(v 3), (v 4)])), ku (ml [(v 5), (iv (ml [(v 3), (v 6)]))])] [] [kd (ex (v 2) (ml [(v 4), (v 5), (iv (v 6))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 4) (ml [(v 5), (iv (ml [(v 2), (v 6)]))])), ku (ml [(v 2), (v 3)])] [] [kd (ex (v 4) (ml [(v 3), (v 5), (iv (v 6))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 4) (ml [(v 3), (v 5), (iv (v 2))])), ku (ml [(v 2), (iv (v 3))])] [] [kd (ex (v 4) (v 5))],
  row (.destr "_exp") "d_exp" [kd (ex (v 5) (ml [(v 4), (iv (v 2))])), ku (ml [(v 2), (v 3), (iv (v 4))])] [] [kd (ex (v 5) (v 3))],
  row (.destr "_exp") "d_exp" [kd (ex (v 5) (iv (ml [(v 2), (v 6)]))), ku (ml [(v 2), (v 3), (iv (v 4))])] [] [kd (ex (v 5) (ml [(v 3), (iv (ml [(v 4), (v 6)]))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 4) (ml [(v 3), (v 5), (iv (v 6))])), ku (iv (ml [(v 2), (v 3)]))] [] [kd (ex (v 4) (ml [(v 5), (iv (ml [(v 2), (v 6)]))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 4) (ml [(v 3), (iv (ml [(v 2), (v 5)]))])), ku (ml [(v 2), (iv (v 3))])] [] [kd (ex (v 4) (iv (v 5)))],
  row (.destr "_exp") "d_exp" [kd (ex (v 2) (ml [(v 3), (iv (v 4))])), ku (ml [(v 4), (iv (ml [(v 3), (v 5)]))])] [] [kd (ex (v 2) (iv (v 5)))],
  row (.destr "_exp") "d_exp" [kd (ex (v 5) (ml [(v 4), (v 6), (iv (v 2))])), ku (ml [(v 2), (v 3), (iv (v 4))])] [] [kd (ex (v 5) (ml [(v 3), (v 6)]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 2) (ml [(v 3), (iv (v 4))])), ku (ml [(v 5), (iv (ml [(v 3), (v 6)]))])] [] [kd (ex (v 2) (ml [(v 5), (iv (ml [(v 4), (v 6)]))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 4) (ml [(v 5), (iv (ml [(v 2), (v 6)]))])), ku (ml [(v 2), (iv (v 3))])] [] [kd (ex (v 4) (ml [(v 5), (iv (ml [(v 3), (v 6)]))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 5) (ml [(v 4), (iv (ml [(v 2), (v 6)]))])), ku (ml [(v 2), (v 3), (iv (v 4))])] [] [kd (ex (v 5) (ml [(v 3), (iv (v 6))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 5) (ml [(v 4), (v 6), (iv (v 2))])), ku (ml [(v 2), (iv (ml [(v 3), (v 4)]))])] [] [kd (ex (v 5) (ml [(v 6), (iv (v 3))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 2) (ml [(v 3), (iv (v 4))])), ku (ml [(v 4), (v 5), (iv (ml [(v 3), (v 6)]))])] [] [kd (ex (v 2) (ml [(v 5), (iv (v 6))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 4) (ml [(v 3), (v 5), (iv (ml [(v 2), (v 6)]))])), ku (ml [(v 2), (iv (v 3))])] [] [kd (ex (v 4) (ml [(v 5), (iv (v 6))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 5) (ml [(v 6), (iv (ml [(v 2), (v 7)]))])), ku (ml [(v 2), (v 3), (iv (v 4))])] [] [kd (ex (v 5) (ml [(v 3), (v 6), (iv (ml [(v 4), (v 7)]))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 5) (ml [(v 4), (v 6), (iv (v 7))])), ku (ml [(v 2), (iv (ml [(v 3), (v 4)]))])] [] [kd (ex (v 5) (ml [(v 2), (v 6), (iv (ml [(v 3), (v 7)]))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 5) (ml [(v 4), (iv (ml [(v 2), (v 6)]))])), ku (ml [(v 2), (iv (ml [(v 3), (v 4)]))])] [] [kd (ex (v 5) (iv (ml [(v 3), (v 6)])))],
  row (.destr "_exp") "d_exp" [kd (ex (v 5) (ml [(v 4), (v 6), (iv (ml [(v 2), (v 7)]))])), ku (ml [(v 2), (v 3), (iv (v 4))])] [] [kd (ex (v 5) (ml [(v 3), (v 6), (iv (v 7))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 2) (ml [(v 3), (v 4), (iv (v 5))])), ku (ml [(v 5), (v 6), (iv (ml [(v 3), (v 7)]))])] [] [kd (ex (v 2) (ml [(v 4), (v 6), (iv (v 7))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 6) (ml [(v 5), (iv (ml [(v 2), (v 7)]))])), ku (ml [(v 2), (v 3), (iv (ml [(v 4), (v 5)]))])] [] [kd (ex (v 6) (ml [(v 3), (iv (ml [(v 4), (v 7)]))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 5) (ml [(v 4), (v 6), (iv (ml [(v 2), (v 7)]))])), ku (ml [(v 2), (iv (ml [(v 3), (v 4)]))])] [] [kd (ex (v 5) (ml [(v 6), (iv (ml [(v 3), (v 7)]))]))],
  row (.destr "_exp") "d_exp" [kd (ex (v 6) (ml [(v 5), (v 7), (iv (ml [(v 2), (v 8)]))])), ku (ml [(v 2), (v 3), (iv (ml [(v 4), (v 5)]))])] [] [kd (ex (v 6) (ml [(v 3), (v 7), (iv (ml [(v 4), (v 8)]))]))],
  row (.destr "_inv") "d_inv" [kd (iv (v 1))] [] [kd (v 1)]
-- END dh_table.py
]

end Tamarin.Cert.DH
