import PAK.ForestValue

/-! Cancelling all untouched summands after one or two deletions. -/
namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

variable {n : ℕ} {S : Finset (Vertex n)} {i j : Fin n} {k l : Fin 38}

theorem slice_at {v : Fin 43} : v.val ∈ slice S i k ↔ limb i k v ∈ S := by
  simp [slice, ← Fin.ext_iff]

theorem slice_erase (S : Finset (Vertex n)) (i : Fin n) (k : Fin 38) (v : Fin 43) :
    slice (S.erase (limb i k v)) i k = (slice S i k).erase v.val := by
  ext w
  simp only [slice, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, limb, ne_eq, Sum.inr.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨u, ⟨ne,hu⟩, rfl⟩
    exact ⟨fun e => ne (Fin.ext e),u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩,rfl⟩
  · rintro ⟨ne,u,hu,rfl⟩
    exact ⟨u,⟨fun e => ne (congrArg Fin.val e),(Finset.mem_filter.mp hu).2⟩,rfl⟩

theorem slice_erase_other (v : Fin 43) (ne : j ≠ i ∨ l ≠ k) :
    slice (S.erase (limb i k v)) j l = slice S j l := by
  unfold slice
  congr 1
  ext u
  have h : limb j l u ≠ limb i k v := by rcases ne with a|b <;> simp [limb, *]
  simp [h]

variable (D : Geography.Input) (c : Fin D.n → Bool) (hc : Geography.Bipartition D c)
local notation "L" => layout D c hc

theorem forest_change (S T : Finset (Vertex D.n)) (i : Fin D.n) (k : Fin 38)
    (eq : ∀ j l, j ≠ i ∨ l ≠ k → slice S j l = slice T j l) :
    (L).forest S ^^^ (L).forest T =
    Tree.sg (copy (lab c i) k) (slice S i k) ^^^ Tree.sg (copy (lab c i) k) (slice T i k) := by
  rw [forest_value, forest_value, total_change _ _ i]
  · apply total_change _ _ k
    intro l hl
    rw [eq i l (.inr hl)]
  · intro j hj
    apply congrArg total
    funext l
    rw [eq j l (.inl hj)]

theorem forest_erase (S : Finset (Vertex D.n)) (i : Fin D.n) (k : Fin 38) (v : Fin 43) :
    (L).forest S ^^^ value (graph D c) (((L).P S).erase (limb i k v)) =
    Tree.sg (copy (lab c i) k) (slice S i k) ^^^
      Tree.sg (copy (lab c i) k) ((slice S i k).erase v.val) := by
  have p : ((L).P S).erase (limb i k v) = (L).P (S.erase (limb i k v)) := by
    ext w
    simp [and_assoc]
  rw [p]
  change (L).forest S ^^^ (L).forest _ = _
  rw [forest_change D c hc _ _ i k (fun _ _ ne => (slice_erase_other v ne).symm), slice_erase]

theorem forest_remove (S : Finset (Vertex D.n)) (i : Fin D.n) (k : Fin 38) (u v : Fin 43) :
    (L).forest S ^^^ value (graph D c) (remove ((L).P S) (limb i k u) (limb i k v)) =
    Tree.sg (copy (lab c i) k) (slice S i k) ^^^
      Tree.sg (copy (lab c i) k) (remove (slice S i k) u.val v.val) := by
  rw [← ((L).internal S (no_post D c hc i k u) (no_post D c hc i k v)).2.2]
  change (L).forest S ^^^ (L).forest _ = _
  rw [forest_change D c hc _ _ i k]
  · simp only [remove, slice_erase]
  · intro j l ne
    simp only [remove, slice_erase_other _ ne]

end PAK.Core
