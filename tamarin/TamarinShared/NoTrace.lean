import Tamarin.DSL.Values
import Tamarin.Semantics.Restrictions

/-! A search tree that closes every branch without a witness proves the universal negation.
    Convert the checked result back to a refutation of the original DSL statement. -/

namespace Tamarin.Cert

open Tamarin.Semantics

def universalNegation (L : Lemma) : Lemma :=
  { L with traceQuantifier := .allTraces, formula := .not L.formula }

/-- A trace cannot model a formula and its negation. As `Models` quantifies
    over sorted valuations, supply a common valuation explicitly. -/
theorem noTrace_of_negation {T : Theory} {L : Lemma}
    (hQ : L.traceQuantifier = .existsTrace)
    (h : Holds FV PV T (universalNegation L)) : ¬ Holds FV PV T L := by
  unfold Holds
  rw [hQ]
  rintro ⟨tr, ht, hL⟩
  let θ : Valuation FV PV := ⟨fun x => match x.sort with
    | .msg | .fresh => .fresh 0
    | .pub => .pub ByteArray.empty
    | .nat => .app BuiltinConstant.natOne [], fun _ => 0⟩
  have hθ : θ.RespectsSorts T.sig := by
    intro x
    cases hx : x.sort <;> simp only [θ, hx, InDomain]
    · exact .fresh 0
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact .one
  have hn : Sat T.sig tr θ (.not L.formula) := h tr ht θ hθ
  exact hn (hL θ hθ)

end Tamarin.Cert
