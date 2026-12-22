import TamarinShared.ProtocolProofs.GroundBindings

namespace Tamarin.Semantics.GroundExecution

/-- Child values of a constructor in a signature without the natural-number built-in. -/
def Value.children {sig : Signature} (hn : sig.nat = false) (v : Value sig) : List (Value sig) :=
  match v with
  | ⟨.app _ xs,h⟩ => xs.attach.map fun x => ⟨x.val,by
      cases h with
      | app _ _ _ dom => exact dom _ x.property
      | nat _ yes _ => simp [hn] at yes⟩
  | _ => []

/-- The caller allocates its own nonce in the ordinary ground-trace semantics. -/
def localNonce (T : Theory) (n : Nat) : List (Application T) :=
  let b : GroundBindings T.sig := { fresh := [("x",n)] }
  [fresh T n,⟨freshKRule,List.mem_append_left _ (List.mem_append_right _ (by simp [messageDeductionRules])),b.subst,b.sorted⟩]

private def publicBytes (T : Theory) (bytes : PV) : Application T :=
  let b : GroundBindings T.sig := {}
  let σ : GSubst FV PV := fun x => if x.sort = .pub then .pub bytes else b.subst x
  ⟨pubKRule,List.mem_append_left _ (List.mem_append_right _ (by simp [messageDeductionRules])),σ,by
    intro x
    by_cases h : x.sort = .pub
    · simpa only [σ,h,if_true] using (show InDomain T.sig .pub (.pub bytes) from ⟨_,rfl⟩)
    · simpa only [σ,if_neg h] using b.sorted x⟩

private theorem childBuilt {sig : Signature} (hn : sig.nat = false) {f xs}
    (h : Msg.Built sig (.app f xs : Message)) : ∀ x ∈ xs, Msg.Built sig x := by
  cases h with
  | app _ _ _ dom => exact dom
  | nat _ yes _ => simp [hn] at yes

mutual
  private def fields {sig : Signature} (hn : sig.nat = false) (known : List Message) :
      (m : Message) → m.Built sig → List (Value sig)
    | .fresh _,_ => []
    | .pub bytes,h => if known.contains (.pub bytes) then [] else [⟨.pub bytes,h⟩]
    | .var x,_ => nomatch x
    | .app f xs,h =>
      if known.contains (.app f xs) then [] else
      fieldList hn known xs (childBuilt hn h) ++ [⟨.app f xs,h⟩]
  private def fieldList {sig : Signature} (hn : sig.nat = false) (known : List Message) :
      (xs : List Message) → (∀ x ∈ xs, Msg.Built sig x) → List (Value sig)
    | [],_ => []
    | x::xs,h => fields hn known x (h _ (.head _)) ++ fieldList hn known xs (fun y hy => h y (.tail _ hy))
end

/-- Assemble a specified ground value from already available fields. This only follows
the supplied syntax tree. The ordinary execution checker validates each emitted step. -/
def assemble {T : Theory} (hn : T.sig.nat = false) (known : List Message) (v : Value T.sig) : List (Application T) :=
  ((fields hn known v.term v.built).eraseDupsBy (fun a b => a.term == b.term)).filterMap fun u =>
    match u.term with
    | .fresh _ => none
    | .pub bytes => some (publicBytes T bytes)
    | .app f _ =>
      let xs := u.children hn
      if h : (T.sig.funs.filter (fun a => !a.priv && !T.sig.destructors.contains a.name)).contains ⟨f,xs.length,false⟩ = true then
        some (construct T f xs h)
      else none
end Tamarin.Semantics.GroundExecution
