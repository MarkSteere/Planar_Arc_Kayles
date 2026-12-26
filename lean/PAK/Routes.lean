import PAK.Attached

/-!
# Removing posts and discarding the copies they leave behind

Keep copies for which at least one post with a potential spoke survives.
When these copies are untouched, the site rules follow from the old ones.
Post uniqueness requires a separate check, because deleting an entrance can
create another exit-only site.
-/

namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open Lax783278.ArcKayles
open scoped Classical

section Trim
variable {n : ℕ} {S : Finset (Vertex n)} {i : Fin n} {k : Fin 38}

def active (S : Finset (Vertex n)) (i : Fin n) (k : Fin 38) : Prop :=
  (A i ∈ S ∧ k.val < 32) ∨ (B i ∈ S ∧ 24 ≤ k.val)

private def keep (S : Finset (Vertex n)) : Vertex n → Prop
  | .inr (.inr (i,k,_)) => active S i k
  | _ => True

noncomputable def trim (S : Finset (Vertex n)) := S.filter (keep S)

@[simp] theorem trim_A : A i ∈ trim S ↔ A i ∈ S := by simp [trim,keep,A]
@[simp] theorem trim_B : B i ∈ trim S ↔ B i ∈ S := by simp [trim,keep,B]

theorem slice_trim : slice (trim S) i k = if active S i k then slice S i k else ∅ := by
  ext x
  have mem (v : Fin 43) : limb i k v ∈ trim S ↔ limb i k v ∈ S ∧ active S i k := Finset.mem_filter
  split <;> rename_i ok <;> simp [slice,mem,ok]

end Trim

variable {D : Geography.Input} {c : Fin D.n → Bool}
  {hc : Geography.Bipartition D c} {S T : Finset (Vertex D.n)}
local notation "L" => layout D c hc
local notation "R" => regular D c hc

private theorem wire_keep {u v : Vertex D.n} (hu : u ∈ S) (hv : v ∈ S)
    (e : Wire D c u v) : keep S u ↔ keep S v := by
  cases e with
  | route => exact Iff.rfl
  | entrance _ _ _ hk _ => exact iff_of_true trivial (.inl ⟨hu,hk⟩)
  | exit i k w h =>
    have le : 24 ≤ k.val := h.elim (fun q => q.1) (fun q => by omega)
    exact iff_of_true trivial (.inr ⟨hu,le⟩)
  | tree => exact Iff.rfl

theorem separate_trim : (L).Separate (trim S) (S \ trim S) := by
  refine ⟨Finset.disjoint_left.mpr (fun _ h t => (Finset.mem_sdiff.mp t).2 h), ?_, ?_⟩
  · intro x hx y hy e
    obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hx,hk⟩ := Finset.mem_filter.mp hx
    apply hn
    refine Finset.mem_filter.mpr ⟨hy,?_⟩
    rcases e.2 with p | p
    · exact (wire_keep hx hy p).mp hk
    · exact (wire_keep hy hx p).mpr hk
  · intro y hy i
    obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hy
    constructor
    · rintro rfl
      exact hn (trim_A.mpr hy)
    · rintro rfl
      exact hn (trim_B.mpr hy)

theorem after_of_trim (good : regular D c hc (trim S)) : (L).After R S := by
  refine ⟨_,_,good,separate_trim,?_⟩
  have sub : trim S ⊆ S := Finset.filter_subset _ _
  ext x
  rw [Finset.mem_union, Finset.mem_sdiff]
  exact ⟨fun h => or_iff_not_imp_left.mpr (fun q => ⟨h,q⟩), fun t => t.elim (@sub x) And.left⟩

/-- A surviving post keeps all copies it used before the deletions. -/
theorem site_trim {i : Fin D.n} (good : site c S i)
    (sub : T ⊆ S) (saved : ∀ k, active T i k → slice T i k = slice S i k) :
    site c (trim T) i := by
  have eq (k : Fin 38) (h : active T i k) : slice (trim T) i k = slice S i k := by
    rw [slice_trim, if_pos h, saved k h]
  have full (k : Fin 38) (h : active T i k) : intact c (trim T) i k ↔ intact c S i k := by
    simp only [intact, eq k h]
  simp only [site, trim_A, trim_B]
  by_cases a : A i ∈ T
  · rw [if_pos a]
    rw [site,if_pos (sub a)] at good
    by_cases b : B i ∈ T
    · rw [if_pos b]
      rw [if_pos (sub b)] at good
      intro k
      have ok : active T i k := by
        by_cases h : k.val < 32
        · exact .inl ⟨a,h⟩
        · exact .inr ⟨b,by omega⟩
      exact (full k ok).mpr (good k)
    rw [if_neg b]
    have exc (k : Fin 38) (h : exception c (trim T) i k) : exception c S i k :=
      ⟨h.1, fun f => h.2 ((full k (.inl ⟨a,h.1⟩)).mpr f)⟩
    refine ⟨?_,?_,?_⟩
    · intro k hk
      rw [slice_trim,if_neg]
      simp [active,b,Nat.not_lt.mpr hk]
    · intro k hk
      rw [eq k (.inl ⟨a,hk.1⟩)]
      split at good
      · exact ((exc k hk).2 (good k)).elim
      · exact good.2.1 k (exc k hk)
    · intro k l hk hl same
      split at good
      · exact ((exc k hk).2 (good k)).elim
      · exact good.2.2 k l (exc k hk) (exc l hl) same
  rw [if_neg a]
  by_cases b : B i ∈ T
  · rw [if_pos b]
    intro k
    split
    · rename_i hk
      apply (full k (.inr ⟨b,hk⟩)).mpr
      simp only [site,sub b,if_true] at good
      split at good
      · exact good k
      · simpa only [if_pos hk] using good k
    · rename_i hk
      simp [slice_trim,active,a,hk]
  · rw [if_neg b]
    intro k
    simp [slice_trim,active,a,b]

theorem after_trim_sites (sub : T ⊆ live D c)
    (uniq : Posts.Unique ((L).A T) ((L).B T)) (good : ∀ i, site c (trim T) i) :
    (L).After R T := by
  apply after_of_trim
  refine ⟨Finset.Subset.trans (Finset.filter_subset _ _) sub,?_,good⟩
  have ae : (L).A (trim T) = (L).A T := by ext j; simp [layout]
  have be : (L).B (trim T) = (L).B T := by ext j; simp [layout]
  rwa [ae,be]

theorem after_posts (rs : regular D c hc S) (sub : T ⊆ S)
    (uniq : Posts.Unique ((L).A T) ((L).B T))
    (saved : ∀ i k, active T i k → slice T i k = slice S i k) :
    (L).After R T :=
  after_trim_sites (Finset.Subset.trans sub rs.1) uniq
    (fun i => site_trim (rs.2.2 i) sub (saved i))

theorem after_route (rs : regular D c hc S) {i j : Fin D.n}
    (uniq : Posts.Unique (((L).A S).erase j) (((L).B S).erase i)) :
    (L).After R (remove S ((L).b i) ((L).a j)) := by
  apply after_posts rs
  · exact Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  · obtain ⟨h,g,_⟩ := (L).external S i j
    rwa [h,g]
  · intro u k _
    have mem (v : Fin 43) :
        limb u k v ∈ remove S ((L).b i) ((L).a j) ↔ limb u k v ∈ S := by
      simp [remove,limb,layout,A,B]
    simp only [slice,mem]

theorem follow (D : Geography.Input) (c : Fin D.n → Bool)
    (hc : Geography.Bipartition D c) : Goal.follow D c hc := by
  intro S e rs he
  exact after_route rs (Posts.preserves D rs.2.1 he)

theorem intoA (D : Geography.Input) (c : Fin D.n → Bool)
    (hc : Geography.Bipartition D c) : Goal.intoA D c hc := by
  intro S i j rs _ _ b _
  apply after_route rs
  have old {v : Fin D.n} (hv : v ∈ ((layout D c hc).B S).erase i)
      (ha : v ∉ ((layout D c hc).A S).erase j) : v ∉ (layout D c hc).A S := by
    have ne : v ≠ j := fun e => b (e ▸ (Finset.mem_erase.mp hv).2)
    exact fun h => ha (Finset.mem_erase.mpr ⟨ne,h⟩)
  intro u hu ha v hv hb
  exact rs.2.1 _ (Finset.mem_erase.mp hu).2 (old hu ha)
    _ (Finset.mem_erase.mp hv).2 (old hv hb)

end PAK.Core
