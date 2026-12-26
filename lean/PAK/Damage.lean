import PAK.Routes

/-!
# Surviving components in damaged copies

At an entrance-only site choose the damaged slots. In each selected slot
the only possible connection to a post goes through x. Keep only the
component containing x, or nothing if x is gone. A single move or a pair
of moves may use this argument with the very same notion of regularity.
-/

namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open scoped Classical

variable {D : Geography.Input} {c : Fin D.n → Bool}
  {hc : Geography.Bipartition D c} {S T : Finset (Vertex D.n)}
  {i : Fin D.n} {K : Fin 38 → Prop}
local notation "L" => layout D c hc
local notation "R" => regular D c hc

private def keepRoot (c : Fin D.n → Bool) (T : Finset (Vertex D.n)) (i : Fin D.n)
    (K : Fin 38 → Prop) : Vertex D.n → Prop
  | .inr (.inr (j,k,v)) => j = i → K k → Tree.Reach (copy (lab c j) k) (slice T j k) v.val
  | _ => True

private noncomputable def cut (c : Fin D.n → Bool) (T : Finset (Vertex D.n))
    (i : Fin D.n) (K : Fin 38 → Prop) := T.filter (keepRoot c T i K)

private theorem in_slice {j : Fin D.n} {k : Fin 38} {v : Fin 43} (p : limb j k v ∈ T) :
    v.val ∈ slice T j k :=
  Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,rfl⟩

private theorem linked {u v : Vertex D.n} (b : B i ∉ T)
    (hu : u ∈ T) (hv : v ∈ T) (e : Wire D c u v) :
    keepRoot c T i K u ↔ keepRoot c T i K v := by
  cases e with
  | route => exact Iff.rfl
  | entrance j k v _ mark =>
    apply iff_of_true trivial
    intro _ _
    have h := in_slice hv
    rw [mark] at h ⊢
    exact .root h
  | exit j k v _ =>
    apply iff_of_true trivial
    intro e _
    exact (b (e ▸ hu)).elim
  | tree j k u v parent =>
    have lt := (edge_spec (label_cases c j) (valid_index (label_cases c j) k) parent).1
    have edge : (Tree.graph (copy (lab c j) k)).Adj u.val v.val := ⟨lt.ne,.inl parent⟩
    constructor
    · intro h eq act
      exact .step (h eq act) edge (in_slice hv)
    · intro h eq act
      exact .step (h eq act) edge.symm (in_slice hu)

private theorem cut_attached (b : B i ∉ T) :
    attached L (cut c T i K) = attached L T := by
  ext v
  rw [mem_attached,mem_attached]
  refine ⟨fun h => h.mono (Finset.filter_subset _ _), fun h => ?_⟩
  induction h with
  | a j h => exact .a j (Finset.mem_filter.mpr ⟨h,trivial⟩)
  | b j h => exact .b j (Finset.mem_filter.mpr ⟨h,trivial⟩)
  | step p e h ih =>
    apply Attached.step ih e
    have hk := (Finset.mem_filter.mp ih.mem).2
    refine Finset.mem_filter.mpr ⟨h,?_⟩
    rcases e.2 with q | q
    · exact (linked b p.mem h q).mp hk
    · exact (linked b h p.mem q).mpr hk

private theorem cut_saved {j : Fin D.n} {k : Fin 38} (h : j ≠ i ∨ ¬ K k) :
    slice (cut c T i K) j k = slice T j k := by
  have mem (v : Fin 43) : limb j k v ∈ cut c T i K ↔ limb j k v ∈ T := by
    have p : keepRoot c T i K (limb j k v) := by
      intro e ok
      exact (h.elim (· e) (· ok)).elim
    exact ⟨fun h => (Finset.mem_filter.mp h).1,fun h => Finset.mem_filter.mpr ⟨h,p⟩⟩
  simp only [slice,mem]

private theorem cut_selected {k : Fin 38} (h : K k) :
    slice (cut c T i K) i k = ∅ ∨
    Tree.IsComponent (copy (lab c i) k) (slice T i k) (slice (cut c T i K) i k) := by
  let r := copy (lab c i) k
  have mem (x : ℕ) : x ∈ slice (cut c T i K) i k ↔ Tree.Reach r (slice T i k) x := by
    constructor
    · intro hv
      obtain ⟨v,hm,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).2).2 rfl h
    · intro p
      have hm : x ∈ slice T i k := by cases p <;> assumption
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hm
      refine in_slice (T := cut c T i K) (j := i) (k := k) (v := v) ?_
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2,fun _ _ => p⟩
  by_cases hx : r.x ∈ slice T i k
  · exact .inr ⟨hx,mem⟩
  · apply Or.inl
    ext v
    rw [mem]
    simp only [Finset.notMem_empty,iff_false]
    intro p
    induction p with
    | root h => exact hx h
    | step _ _ _ ih => exact ih

private theorem site_changed
    (rs : regular D c hc S) (sub : T ⊆ S) (a : A i ∈ T) (b : B i ∉ T)
    (saved : ∀ l : Fin 38, l.val < 32 → ¬ K l → slice T i l = slice S i l)
    (alone : ∀ k, K k → ∀ l : Fin 38, l ≠ k → l.val < 32 →
      index (lab c i) l = index (lab c i) k → ¬ K l ∧ intact c S i l)
    (fam : ∀ k, K k → ∀ d, Tree.IsComponent (copy (lab c i) k) (slice T i k) d →
      Tree.Remnant (lab c i) (index (lab c i) k) d) :
    site c (trim (cut c T i K)) i := by
  let U := cut c T i K
  let C := trim U
  have a' : A i ∈ U := Finset.mem_filter.mpr ⟨a,trivial⟩
  have b' : B i ∉ U := fun h => b (Finset.mem_filter.mp h).1
  have eq (l : Fin 38) (hl : l.val < 32) : slice C i l = slice U i l := by
    exact slice_trim.trans (if_pos (.inl ⟨a',hl⟩))
  have old (l : Fin 38) (hl : l.val < 32) (ne : ¬ K l) :
      slice C i l = slice S i l :=
    (eq l hl).trans ((cut_saved (.inr ne)).trans (saved l hl ne))
  have exc (l : Fin 38) (hl : exception c C i l) (ne : ¬ K l) : exception c S i l :=
    ⟨hl.1,fun f => hl.2 ((old l hl.1 ne).trans f)⟩
  have forced (k : Fin 38) (hk : K k) (l : Fin 38) (hl : exception c C i l)
      (same : index (lab c i) l = index (lab c i) k) : l = k := by
    by_contra ne
    obtain ⟨hn,f⟩ := alone k hk l ne hl.1 same
    exact (exc l hl hn).2 f
  have good := rs.2.2 i
  rw [site,if_pos (sub a)] at good
  rw [site,if_pos (trim_A.mpr a'), if_neg (fun t => b' (trim_B.mp t))]
  refine ⟨?_,?_,?_⟩
  · intro k hk
    have no : ¬ active U i k := fun h => h.elim (fun p => (Nat.not_lt.mpr hk) p.2)
      (fun p => b' p.1)
    exact slice_trim.trans (if_neg no)
  · intro k hk
    by_cases h : K k
    · rw [eq k hk.1]
      exact (cut_selected h).imp_right (fam k h _)
    rw [old k hk.1 h]
    split at good
    · exact ((exc k hk h).2 (good k)).elim
    · exact good.2.1 k (exc k hk h)
  · intro k l hk hl same
    by_cases h : K k
    · exact (forced k h l hl same.symm).symm
    by_cases g : K l
    · exact forced l g k hk same
    split at good
    · exact ((exc k hk h).2 (good k)).elim
    · exact good.2.2 k l (exc k hk h) (exc l hl g) same

/-- Simultaneous damage at distinct indices of a newly or previously
entrance-only site. All other copies at each affected index remain intact. -/
theorem after_damages
    (rs : regular D c hc S) (sub : T ⊆ S)
    (uniq : Posts.Unique ((L).A T) ((L).B T))
    (a : A i ∈ T) (b : B i ∉ T)
    (_hk : ∀ k, K k → k.val < 32)
    (saved : ∀ j l, active T j l → (j ≠ i ∨ ¬ K l) → slice T j l = slice S j l)
    (alone : ∀ k, K k → ∀ l : Fin 38, l ≠ k → l.val < 32 →
      index (lab c i) l = index (lab c i) k → ¬ K l ∧ intact c S i l)
    (fam : ∀ k, K k → ∀ d, Tree.IsComponent (copy (lab c i) k) (slice T i k) d →
      Tree.Remnant (lab c i) (index (lab c i) k) d) :
    (L).After R T := by
  let U := cut c T i K
  have sub' : U ⊆ T := Finset.filter_subset _ _
  have ae (j) : A j ∈ U ↔ A j ∈ T :=
    ⟨fun h => sub' h,fun h => Finset.mem_filter.mpr ⟨h,trivial⟩⟩
  have be (j) : B j ∈ U ↔ B j ∈ T :=
    ⟨fun h => sub' h,fun h => Finset.mem_filter.mpr ⟨h,trivial⟩⟩
  rw [after_iff, ← cut_attached (K := K) b, ← after_iff]
  apply after_trim_sites (Finset.Subset.trans sub' (Finset.Subset.trans sub rs.1))
  · have e : (L).A U = (L).A T := by ext j; simp [layout,ae]
    have f : (L).B U = (L).B T := by ext j; simp [layout,be]
    rwa [e,f]
  intro j
  by_cases h : j = i
  · subst j
    exact site_changed rs sub a b
      (fun l lt ne => saved i l (.inl ⟨a,lt⟩) (.inr ne)) alone fam
  apply site_trim (rs.2.2 j) (Finset.Subset.trans sub' sub)
  intro l hl
  have act : active T j l := by simpa only [active,ae,be] using hl
  exact (cut_saved (.inl h)).trans (saved j l act (.inl h))

/-- One exceptional physical copy, which may itself have been damaged earlier. -/
theorem after_damage {k : Fin 38}
    (rs : regular D c hc S) (sub : T ⊆ S)
    (uniq : Posts.Unique ((L).A T) ((L).B T))
    (a : A i ∈ T) (b : B i ∉ T) (hk : k.val < 32)
    (saved : ∀ j l, active T j l → (j ≠ i ∨ l ≠ k) → slice T j l = slice S j l)
    (alone : ∀ l : Fin 38, l ≠ k → l.val < 32 →
      index (lab c i) l = index (lab c i) k → intact c S i l)
    (fam : ∀ d, Tree.IsComponent (copy (lab c i) k) (slice T i k) d →
      Tree.Remnant (lab c i) (index (lab c i) k) d) :
    (L).After R T := by
  refine after_damages (K := fun l => l = k) rs sub uniq a b ?_ saved ?_ ?_
  · rintro _ rfl; exact hk
  · rintro _ rfl l ne le same; exact ⟨ne,alone l ne le same⟩
  · rintro _ rfl; exact fam

end PAK.Core
