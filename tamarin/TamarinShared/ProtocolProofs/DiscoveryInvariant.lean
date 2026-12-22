import TamarinShared.ProtocolProofs.DiscoveryPolicy

namespace Tamarin.Semantics.DiscoveryMask
open Exposure

def Policy.bindings (P : Policy) (r : Rule) : List (Var × Layout) :=
  r.premises.flatMap fun p => (P.inputs p).flatMap fun (t,s) => (encode t).fields s

def Policy.known (P : Policy) (registration : String) (r : Rule) (v : Var) : Option Layout :=
  if v.sort = .pub then some .zero else
  if ⟨"Fr",false,[.var v]⟩ ∈ r.premises then
    some (if r.conclusions.any (·.name == registration) then .full else .zero)
  else (P.bindings r).lookup v

def Policy.check (P : Policy) (registration : String) (r : Rule) : Bool :=
  (r.conclusions ++ r.actions).all (fun p => P.compatible r p &&
    (P.outputs p).all (fun (t,s) => decide ((encode t).infer (P.known registration r) = some s)))

theorem Policy.known_sound {T : Theory} {ex : Execution FV PV T.sig.equations}
    (P : Policy) (reg : String) (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (ok : (model ex reg).Respects T.sig.equations) (laws : TagLaws T.sig.equations)
    (pre : ∀ p ∈ r.premises, Safe P ((model ex reg).onClass ok) (p.inst _ σ))
    (v : Var) (s : Layout) (h : P.known reg r v = some s) : environment ex reg σ v = s.bits := by
  unfold known at h
  split at h <;> rename_i test
  · obtain rfl := Option.some.inj h
    have dom := fire.sorted v
    rw [test] at dom
    obtain ⟨_,eq⟩ := dom
    unfold environment
    rw [eq]
    rfl
  · split at h
    next fresh =>
      obtain rfl := Option.some.inj h
      have value := freshField valid fire clean reg ok v fresh
      cases b : r.conclusions.any (·.name == reg) <;> simpa [b,environment,Layout.bits] using value
    next =>
      obtain ⟨l₁,l₂,hlist,_⟩ := List.lookup_eq_some_iff.mp h
      have mem : (v,s) ∈ P.bindings r := by rw [hlist]; simp
      obtain ⟨p,hp,term⟩ := List.mem_flatMap.mp mem
      obtain ⟨⟨t,l⟩,ht,hv⟩ := List.mem_flatMap.mp term
      exact Expression.fields_sound _ _ _ (input_values P ok laws p σ (pre _ hp) (t,l) ht) hv

theorem Policy.preserves {T : Theory} {ex : Execution FV PV T.sig.equations}
    (P : Policy) (reg : String) (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (ok : (model ex reg).Respects T.sig.equations) (laws : TagLaws T.sig.equations)
    (pre : ∀ p ∈ r.premises, Safe P ((model ex reg).onClass ok) (p.inst _ σ))
    (checked : P.check reg r = true) (p : Fact TheoryTerm) (hp : p ∈ r.conclusions ++ r.actions) :
    Safe P ((model ex reg).onClass ok) (p.inst _ σ) := by
  have cfg := List.all_eq_true.mp checked p hp
  simp only [Bool.and_eq_true] at cfg
  apply safe_of_outputs P ok laws r p σ pre cfg.1
  intro a ha
  exact Expression.infer_sound _ _ (P.known_sound reg valid fire clean ok laws pre)
    _ (of_decide_eq_true (List.all_eq_true.mp cfg.2 a ha))

end Tamarin.Semantics.DiscoveryMask
