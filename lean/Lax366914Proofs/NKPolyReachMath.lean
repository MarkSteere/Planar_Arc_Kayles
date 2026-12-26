import Lax366914Proofs.OneExitBase

/-! The directed search stabilizes in at most n rounds. Each nonstationary
round adds a vertex, and at least the start was already present at round zero. -/

namespace Lax366914Proofs.OneExit

open Lax366914.Geography
open scoped Classical

variable (G : Input)

def flood : ℕ → Fin G.n → Prop
  | 0, v => v = G.start
  | k + 1, v => flood k v ∨ ∃ u, flood k u ∧ step G u v

private noncomputable def layer (r : ℕ) : Finset (Fin G.n) :=
  Finset.univ.filter (flood G r)

private theorem in_layer (k : ℕ) (v : Fin G.n) :
    v ∈ layer G k ↔ flood G k v := by simp [layer]

private theorem grows (k : ℕ) :
    layer G k = layer G (k + 1) ∨ k < (layer G k).card := by
  induction k with
  | zero =>
    right
    apply Finset.card_pos.mpr
    exact ⟨G.start,(in_layer _ _ _).mpr rfl⟩
  | succ k ih =>
    by_cases he : layer G k = layer G (k + 1)
    · left
      have hf : flood G k = flood G (k+1) := by
        funext u
        apply propext
        rw [← in_layer, ← in_layer, he]
      ext v
      rw [in_layer, in_layer]
      change (flood G k v ∨ ∃ u, flood G k u ∧ step G u v) ↔
        (flood G (k+1) v ∨ ∃ u, flood G (k+1) u ∧ step G u v)
      rw [hf]
    · right
      have hsub : layer G k ⊆ layer G (k+1) := by
        intro v hv
        exact (in_layer G _ _).mpr (Or.inl ((in_layer G _ _).mp hv))
      have hss : layer G k ⊂ layer G (k+1) := ⟨hsub, fun hr => he (Finset.Subset.antisymm hsub hr)⟩
      exact lt_of_le_of_lt (ih.resolve_left he) (Finset.card_lt_card hss)

private theorem flood_reach (k : ℕ) (v : Fin G.n) (hv : flood G k v) : reach G v := by
  induction k generalizing v with
  | zero =>
    change v = G.start at hv
    subst v
    exact .refl
  | succ k ih =>
    rcases hv with old | ⟨u,hu,he⟩
    · exact ih _ old
    · exact Relation.ReflTransGen.tail (ih _ hu) he

theorem flood_iff (v : Fin G.n) : flood G G.n v ↔ reach G v := by
  have stable : layer G G.n = layer G (G.n + 1) := by
    apply (grows G G.n).resolve_right
    exact not_lt.mpr (by simpa using Finset.card_le_univ (layer G G.n))
  refine ⟨flood_reach G _ _,fun h => ?_⟩
  unfold reach at h
  induction h with
  | refl =>
    have hs (r : ℕ) : flood G r G.start := by
      induction r with
      | zero => exact rfl
      | succ _ ih => exact Or.inl ih
    exact hs _
  | tail _ hnext ih =>
    rw [← in_layer, stable, in_layer]
    exact Or.inr ⟨_,ih,hnext⟩

end Lax366914Proofs.OneExit
