import Lax512824Proofs.GeoRoles.RealSeparation
import Lax512824Proofs.GeoRoles.InputRoles
import Lax512824Proofs.GeoRoles.Plane

/-! Transfer the separation inequalities to the real plane and transport the
drawing from roles to the numbered vertices of the unchanged input. -/
namespace Lax512824Proofs.GeoRoles
open Lax512824.Geography
open DrawingReview

private def label (w : List Bool) (i : Fin (input w).n) := (vertexRoles w i).val

private theorem label_inj (w : List Bool) : Function.Injective (label w) :=
  fun _ _ h => (vertexRoles w).injective (Subtype.ext h)

private theorem orient {w : List Bool} {i j : Fin (input w).n}
    (h : (underlying (input w)).Adj i j) :
    (label w i, label w j) ∈ (build w).arcs ∨ (label w j, label w i) ∈ (build w).arcs :=
  h.2.imp (input_arc_iff w i j).mp (input_arc_iff w j i).mp

private def position (w : List Bool) (i : Fin (input w).n) :=
  loc (build w).order (label w i)

private theorem numbered_edges {w : List Bool} {a b c d : Fin (input w).n}
    (hab : (underlying (input w)).Adj a b) (hcd : (underlying (input w)).Adj c d)
    (hs : Disjoint ({a,b} : Set (Fin (input w).n)) {c,d}) :
    Disjoint (segment ℝ (position w a) (position w b))
      (segment ℝ (position w c) (position w d)) := by
  have ne {i j} (hi : i ∈ ({a,b} : Set (Fin (input w).n))) (hj : j ∈ ({c,d} : Set _)) :
      label w i ≠ label w j := by
    intro h
    exact (Set.disjoint_left.mp hs hi) ((label_inj w h).symm ▸ hj)
  have ac := ne (i := a) (j := c) (by simp) (by simp)
  have ad := ne (i := a) (j := d) (by simp) (by simp)
  have bc := ne (i := b) (j := c) (by simp) (by simp)
  have bd := ne (i := b) (j := d) (by simp) (by simp)
  rcases orient hab with h | h <;> rcases orient hcd with k | k
  · exact real_apart (word_edges w h k ⟨ac,ad,bc,bd⟩)
  · rw [segment_symm ℝ (position w c)]
    exact real_apart (word_edges w h k ⟨ad,ac,bd,bc⟩)
  · rw [segment_symm ℝ (position w a)]
    exact real_apart (word_edges w h k ⟨bc,bd,ac,ad⟩)
  · rw [segment_symm ℝ (position w a), segment_symm ℝ (position w c)]
    exact real_apart (word_edges w h k ⟨bd,bc,ad,ac⟩)

private theorem numbered_point {w : List Bool} {a b c : Fin (input w).n}
    (hab : (underlying (input w)).Adj a b) (hca : c ≠ a) (hcb : c ≠ b) :
    position w c ∉ segment ℝ (position w a) (position w b) := by
  have ha : label w a ≠ label w c := fun h => hca (label_inj w h).symm
  have hb : label w b ≠ label w c := fun h => hcb (label_inj w h).symm
  have hz : label w c ∈ (build w).roles := (vertexRoles w c).property
  rcases orient hab with h | h
  · exact fun hp => Set.disjoint_left.mp (real_apart (word_points w h hz ha hb)) hp
      (left_mem_segment ℝ _ _)
  · rw [segment_symm]
    exact fun hp => Set.disjoint_left.mp (real_apart (word_points w h hz hb ha)) hp
      (left_mem_segment ℝ _ _)

private theorem position_inj (w : List Bool) : Function.Injective (position w) := by
  intro i j he
  apply label_inj w
  exact word_injective w (vertexRoles w i).property (vertexRoles w j).property (loc_inj he)

/-- C1. The drawing has exactly the real casts of the prescribed integer points. -/
theorem drawing (w : List Bool) :
    ∃ D : Lax68.StraightLineDrawings.StraightLineDrawing (underlying (input w)),
      ∀ i : Fin (input w).n,
        D.point i = (let p := (vertexRoles w i).val.point (build w).order
                     ((p.1 : ℝ), (p.2 : ℝ))) :=
  ⟨⟨position w, position_inj w, numbered_point, numbered_edges⟩, fun _ => rfl⟩

end Lax512824Proofs.GeoRoles
