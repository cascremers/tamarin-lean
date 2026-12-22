import Std

namespace Tamarin.TaggedColumns
variable {K V A : Type}

/-- The outer tag must be recoverable from a packed column. The payload may
have several equivalent representatives. -/
structure Codec (K V A : Type) where
  pack : K → V → A
  distinguish : ∀ {k l x y}, pack k x = pack l y → k = l

def Codec.present (c : Codec K V A) (a : A) := ∃ k v, c.pack k v = a

noncomputable def Codec.key (c : Codec K V A) (a : A) : Option K := by
  classical
  exact if h : c.present a then some h.choose else none

theorem Codec.key_pack (c : Codec K V A) (k : K) (v : V) : c.key (c.pack k v) = some k := by
  have h : c.present (c.pack k v) := ⟨k,v,rfl⟩
  simp only [Codec.key,dif_pos h,Option.some.injEq]
  exact c.distinguish h.choose_spec.choose_spec

def Valid (c : Codec K V A) (tags : List K) (xs : List A) : Prop :=
  (xs.map c.key).Perm (tags.map some) ∧ ∀ x ∈ xs, c.present x

theorem Valid.perm {c : Codec K V A} {tags : List K} {xs ys : List A}
    (h : Valid c tags xs) (p : ys.Perm xs) : Valid c tags ys :=
  ⟨(p.map _).trans h.1,fun x hx => h.2 x (p.mem_iff.mp hx)⟩

/-- Replace a group of record fields, retaining the tags and every unused field. -/
theorem Valid.replace {c : Codec K V A} {tags : List K} {old new rest : List A}
    (h : Valid c tags (old ++ rest)) (same : (new.map c.key).Perm (old.map c.key))
    (ok : ∀ x ∈ new, c.present x) : Valid c tags (new ++ rest) := by
  constructor
  · rw [List.map_append]
    exact (same.append_right _).trans (by simpa only [List.map_append] using h.1)
  · intro x hx
    rcases List.mem_append.mp hx with hn | hr
    · exact ok x hn
    · exact h.2 x (List.mem_append_right _ hr)

private theorem eq_of_same_key {key : A → Option K} {xs : List A} (unique : (xs.map key).Nodup)
    {x y : A} (hx : x ∈ xs) (hy : y ∈ xs) (eq : key x = key y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨outside,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hx with ax | tx
    · rcases List.mem_cons.mp hy with ay | ty
      · exact ax.trans ay.symm
      · subst x
        exact False.elim (outside (eq ▸ List.mem_map_of_mem ty))
    · rcases List.mem_cons.mp hy with ay | ty
      · subst y
        exact False.elim (outside (eq ▸ List.mem_map_of_mem tx))
      · exact ih tail tx ty

theorem Valid.packed_unique {c : Codec K V A} {tags : List K} {xs : List A}
    (h : Valid c tags xs) (unique : tags.Nodup) {k : K} {a b : V}
    (ha : c.pack k a ∈ xs) (hb : c.pack k b ∈ xs) : c.pack k a = c.pack k b :=
  eq_of_same_key (h.1.nodup_iff.mpr (unique.map some (fun _ _ ne eq => ne (Option.some.inj eq))))
    ha hb (by rw [c.key_pack,c.key_pack])

/-- Choose a well-formed payload for each named column of a record. -/
theorem Valid.witness [Inhabited V] {c : Codec K V A} {tags : List K} {xs : List A}
    (h : Valid c tags xs) (unique : tags.Nodup) :
    ∃ payload : K → V, xs.Perm (tags.map (fun k => c.pack k (payload k))) := by
  classical
  let payload (k : K) : V := if ex : ∃ v, c.pack k v ∈ xs then ex.choose else default
  refine ⟨payload,?_⟩
  have nd : (xs.map c.key).Nodup := h.1.nodup_iff.mpr (unique.map some (fun _ _ ne eq => ne (Option.some.inj eq)))
  let render (k : Option K) : Option A := k.map (fun t => c.pack t (payload t))
  have same (a : A) (mem : a ∈ xs) : render (c.key a) = some a := by
    obtain ⟨k,v,rfl⟩ := h.2 a mem
    have ex : ∃ v, c.pack k v ∈ xs := ⟨v,mem⟩
    simp only [render,c.key_pack,Option.map_some,Option.some.injEq,payload,dif_pos ex]
    exact eq_of_same_key nd ex.choose_spec mem (by simp only [c.key_pack])
  have out := h.1.map render
  simp only [List.map_map] at out
  have left : xs.map (render ∘ c.key) = xs.map some := List.map_congr_left same
  rw [left] at out
  have p := out.filterMap id
  simpa [List.filterMap_map,Function.comp_def,render] using p

end Tamarin.TaggedColumns
