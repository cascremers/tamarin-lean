import TamarinShared.ProtocolProofs.GuardedResponse
import TamarinShared.ProtocolProofs.ExposureFlow

namespace Tamarin.Semantics.GuardedEnvelope
open Exposure
mutual
def sites (requests : Bool) : TheoryTerm → List TheoryTerm
  | .fresh v => nomatch v
  | .pub _ | .var _ => []
  | .app f xs => (if f.text = "https_response" ∨ (f.text == "https_request" && requests) = true then [.app f xs] else []) ++ sitesList requests xs
def sitesList (requests : Bool) : List TheoryTerm → List TheoryTerm
  | [] => []
  | x :: xs => sites requests x ++ sitesList requests xs
end

mutual
theorem agree (requests : Bool) (a b : Policy) (t : TheoryTerm) (same : ∀ s ∈ sites requests t, a s = b s) :
    encode requests a t = encode requests b t := by
  cases t with
  | fresh v => cases v
  | pub => rfl
  | var => rfl
  | app f xs =>
    have args := agreeList requests a b xs (fun s hs => same s (List.mem_append_right _ hs))
    simp only [encode,args]
    by_cases h : f.text = "https_response"
    · have eq := same (.app f xs) (by simp [sites,h])
      simp only [eq]
    · by_cases req : (f.text == "https_request" && requests) = true
      · have eq := same (.app f xs) (by simp [sites,req])
        simp only [eq]
      · simp [h,req]
theorem agreeList (requests : Bool) (a b : Policy) (xs : List TheoryTerm) (same : ∀ s ∈ sitesList requests xs, a s = b s) :
    encodeList requests a xs = encodeList requests b xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [encodeList,agree requests a b x (fun s hs => same s (List.mem_append_left _ hs)),
      agreeList requests a b xs (fun s hs => same s (List.mem_append_right _ hs))]
end

def contexts (requests : Bool) (r : Rule) :=
  ((r.premises ++ r.conclusions ++ r.actions).flatMap (fun p => p.args.flatMap (sites requests))).eraseDups

def selections : List TheoryTerm → List (List TheoryTerm)
  | [] => [[]]
  | x :: xs => let rest := selections xs; rest ++ rest.map (x :: ·)

theorem selection_mem (policy : Policy) (xs : List TheoryTerm) :
    xs.filter policy ∈ selections xs := by
  induction xs with
  | nil => exact List.mem_singleton_self _
  | cons x xs ih =>
    cases h : policy x <;> simp only [selections,List.filter_cons,h]
    · exact List.mem_append_left _ ih
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)

def chosen (requests : Bool) (r : Rule) (policy : Policy) := (contexts requests r).filter policy

theorem encoded (requests : Bool) {r : Rule} (policy : Policy) {p : Fact TheoryTerm}
    (mem : p ∈ r.premises ++ r.conclusions ++ r.actions) {t : TheoryTerm} (arg : t ∈ p.args) :
    encode requests ((chosen requests r policy).contains ·) t = encode requests policy t := by
  apply agree requests
  intro s hs
  have ctx : s ∈ contexts requests r := by
    apply List.mem_eraseDups.mpr
    exact List.mem_flatMap.mpr ⟨p,mem,List.mem_flatMap.mpr ⟨t,arg,hs⟩⟩
  cases h : policy s <;> simp [chosen,List.contains_iff_mem,ctx,h]

def inputs (requests : Bool) (hidden : List TheoryTerm) (cols : Columns) (r : Rule) :=
  (r.premises.flatMap (select cols)).flatMap fun t => (encode requests (hidden.contains ·) t).fields

abbrev Extra := Rule → List TheoryTerm → Var → Bool

def check (requests : Bool) (cols : Columns) (extra : Extra) (r : Rule) (hidden : List TheoryTerm) : Bool :=
  let allowed (v : Var) := v.sort == .pub || (inputs requests hidden cols r).contains v || extra r hidden v
  (r.conclusions ++ r.actions).all (fun p => (select cols p).all (fun t => (encode requests (hidden.contains ·) t).needs.all allowed))

def exceptions (requests : Bool) (rules : List Rule) (cols : Columns) (extra : Extra) :=
  rules.flatMap (fun r => ((selections (contexts requests r)).filter (fun h => !check requests cols extra r h)).map (r, ·))

theorem checked_of_exceptions (requests : Bool) {r : Rule} {rules : List Rule} (member : r ∈ rules) (cols : Columns)
    (extra : Extra) (policy : Policy) (allowed : (r,chosen requests r policy) ∉ exceptions requests rules cols extra) :
    check requests cols extra r (chosen requests r policy) = true := by
  cases h : check requests cols extra r (chosen requests r policy)
  · apply False.elim
    apply allowed
    exact List.mem_flatMap.mpr ⟨r,member,List.mem_map.mpr ⟨_,List.mem_filter.mpr
      ⟨selection_mem policy (contexts requests r),by change (!check requests cols extra r (chosen requests r policy)) = true; simp [h]⟩,rfl⟩⟩
  · rfl

end Tamarin.Semantics.GuardedEnvelope

namespace Tamarin.Semantics.GuardedResponse
open Exposure
export GuardedEnvelope (selections selection_mem Extra)
abbrev sites := GuardedEnvelope.sites false
abbrev sitesList := GuardedEnvelope.sitesList false
abbrev contexts := GuardedEnvelope.contexts false
abbrev chosen := GuardedEnvelope.chosen false
abbrev inputs := GuardedEnvelope.inputs false
abbrev check := GuardedEnvelope.check false
abbrev exceptions := GuardedEnvelope.exceptions false
theorem agree (a b : Policy) (t : TheoryTerm) (same : ∀ s ∈ sites t, a s = b s) :
    encode a t = encode b t :=
  GuardedEnvelope.agree false a b t same
theorem agreeList (a b : Policy) (xs : List TheoryTerm) (same : ∀ s ∈ sitesList xs, a s = b s) :
    encodeList a xs = encodeList b xs :=
  GuardedEnvelope.agreeList false a b xs same
theorem encoded {r : Rule} (policy : Policy) {p : Fact TheoryTerm}
    (mem : p ∈ r.premises ++ r.conclusions ++ r.actions) {t : TheoryTerm} (arg : t ∈ p.args) :
    encode ((chosen r policy).contains ·) t = encode policy t :=
  GuardedEnvelope.encoded false policy mem arg
theorem checked_of_exceptions {r : Rule} {rules : List Rule} (member : r ∈ rules) (cols : Columns)
    (extra : Extra) (policy : Policy) (allowed : (r,chosen r policy) ∉ exceptions rules cols extra) :
    check cols extra r (chosen r policy) = true :=
  GuardedEnvelope.checked_of_exceptions false member cols extra policy allowed
end Tamarin.Semantics.GuardedResponse
