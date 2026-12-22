import TamarinShared.ProtocolProofs.TupleTags

namespace Tamarin.Semantics
open TupleTags

variable {F P : Type} [PubConst P] {T : Theory}

structure TagSignature (F P : Type) [PubConst P] (E : List Equation) : Prop where
  fstEq : Tamarin.Semantics.Signature.pairing.rules[0] ∈ E
  sndEq : Tamarin.Semantics.Signature.pairing.rules[1] ∈ E
  literals : ∀ a b, Msg.cls E (.pub (PubConst.const a) : Msg F P) = Msg.cls E (.pub (PubConst.const b)) → a = b

theorem TagSignature.fits {E : List Equation} (sig : TagSignature F P E) (tags : List Tag)
    {p : Fact TheoryTerm} {σ : GSubst F P} {args : List (MsgE F P E)} (same : (p.inst E σ).args = args)
    (seen : ∀ tag ∈ tags, tag.holds args) : tags.all (fun tag => tag.fits p) = true :=
  List.all_eq_true.mpr (fun tag h => tag.fits_of_holds sig.fstEq sig.sndEq sig.literals _ σ (same ▸ seen tag h))

theorem Theory.taggedEmission {tr : Trace F P T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (sig : TagSignature F P T.sig.equations) {t : Rat} {name : String} {args : List (MsgE F P T.sig.equations)}
    (event : tr.actionOccursAt ⟨name,false,args⟩ t) (tags : List Tag) (seen : ∀ tag ∈ tags, tag.holds args) :
    ∃ ep ∈ (T.emitters name).filter (fun ep => tags.all (fun tag => tag.fits ep.2)),
      ∃ σ, FiringAt T tr t ep.1 σ ∧ (ep.2.inst _ σ).args = args := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action valid event
  have same := congrArg (fun f : GFact F P T.sig.equations => f.args) eq
  exact ⟨ep,List.mem_filter.mpr ⟨he,sig.fits tags same seen⟩,σ,fire,same⟩

/-- Use literal fields of a premise to select its possible source rules. -/
theorem FiringAt.taggedOrigin {tr : Trace F P T.sig.equations} {t r σ} (fire : FiringAt T tr t r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (sig : TagSignature F P T.sig.equations)
    (tags : List Tag) (seen : ∀ tag ∈ tags, tag.holds (p.inst T.sig.equations σ).args) :
    ∃ ep ∈ (T.producers p.name).filter (fun ep => tags.all (fun tag => tag.fits ep.2)),
      ∃ τ u, u < t ∧ FiringAt T tr u ep.1 τ ∧ (ep.2.inst T.sig.equations τ).args = (p.inst T.sig.equations σ).args := by
  obtain ⟨ep,he,τ,u,lt,origin,eq⟩ := fire.origin p hp
  have same := congrArg (fun f : GFact F P T.sig.equations => f.args) eq
  exact ⟨ep,List.mem_filter.mpr ⟨he,sig.fits tags same seen⟩,τ,u,lt,origin,same⟩

def forwards (source : String) (ep : Rule × Fact TheoryTerm) : Bool :=
  ep.1.premises.any fun p => p.name == source && p.args == ep.2.args

private theorem forwarding {ep : Rule × Fact TheoryTerm} {σ : GSubst F P} {source}
    (check : forwards source ep = true) (E : List Equation) :
    ∃ p ∈ ep.1.premises, p.name = source ∧ (p.inst E σ).args = (ep.2.inst E σ).args := by
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp check
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨p,hp,h.1,congrArg (List.map (fun x : TheoryTerm => (x.inst σ).cls E)) h.2⟩

/-- Recover a send through two successive state facts. The middle transition
may depend on a trace assumption, for example the absence of a channel reveal. -/
theorem FiringAt.channelOrigin {tr : Trace F P T.sig.equations} {t r σ} (fire : FiringAt T tr t r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (middle source : String)
    (dest : (T.producers p.name).all (forwards middle) = true)
    (transit : ∀ ep ∈ T.producers middle, ∀ τ u, FiringAt T tr u ep.1 τ → forwards source ep = true)
    (sig : TagSignature F P T.sig.equations) (tags : List Tag) (seen : ∀ tag ∈ tags, tag.holds (p.inst T.sig.equations σ).args) :
    ∃ ep ∈ (T.producers source).filter (fun ep => tags.all (fun tag => tag.fits ep.2)),
      ∃ τ u, u < t ∧ FiringAt T tr u ep.1 τ ∧ (ep.2.inst T.sig.equations τ).args = (p.inst T.sig.equations σ).args := by
  obtain ⟨d,hd,τ,u,lu,deliver,eq1⟩ := fire.origin p hp
  obtain ⟨dp,hdp,dname,du⟩ := forwarding (σ := τ) (List.all_eq_true.mp dest d hd) T.sig.equations
  obtain ⟨s,hs,ρ,v,lv,carry,eq2⟩ := deliver.origin dp hdp
  rw [dname] at hs
  obtain ⟨sp,hsp,sname,sv⟩ := forwarding (σ := ρ) (transit s hs ρ v carry) T.sig.equations
  obtain ⟨ep,he,π,w,lw,send,eq3⟩ := carry.origin sp hsp
  rw [sname] at he
  have same := (congrArg (fun f : GFact F P T.sig.equations => f.args) eq3).trans
    (sv.trans ((congrArg (fun f : GFact F P T.sig.equations => f.args) eq2).trans
      (du.trans (congrArg (fun f : GFact F P T.sig.equations => f.args) eq1))))
  exact ⟨ep,List.mem_filter.mpr ⟨he,sig.fits tags same seen⟩,π,w,Std.lt_trans lw (Std.lt_trans lv lu),send,same⟩

end Tamarin.Semantics
