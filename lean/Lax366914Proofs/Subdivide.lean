import Lax366914Proofs.Wedge

/-!
Step D. Split along the old edge xP. In the new graph that edge is absent.
The only possible retained collinear edges point in the opposite direction.
-/

set_option autoImplicit false
namespace Lax366914Proofs.Geo
open Lax366914Proofs.DrawingProbe Lax68.StraightLineDrawings

private lemma positive_projection_D {u : Point} (hu : u ≠ 0) :
    ∃ f : Point →ₗ[ℝ] ℝ, 0 < f u := by
  refine ⟨crossLinear (u.2,-u.1),?_⟩
  change 0 < u.2 * u.2 - (-u.1) * u.1
  rw [neg_mul, sub_neg_eq_add]
  by_cases h : u.1 = 0
  · have hn : u.2 ≠ 0 := fun hz => hu (Prod.ext h hz)
    exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hn) (mul_self_nonneg _)
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h)

/-- Choose a line separating the old ray to a from the ray to P.
For opposite collinear rays the projection on the latter suffices. -/
private lemma separate_D {V : Type*} {G : SimpleGraph V}
    (D : StraightLineDrawing G) {x P a : V} (hxP : G.Adj x P)
    (ha : DrawingCell G x a) (hne : a ≠ P) :
    ∃ f : Point →ₗ[ℝ] ℝ,
      f (D.point a - D.point x) ≤ 0 ∧ 0 < f (D.point P - D.point x) := by
  have hU := sub_ne_zero.mpr (D.injective.ne hxP.ne.symm)
  rcases ha with rfl | ha
  · obtain ⟨f,hf⟩ := positive_projection_D hU
    exact ⟨f, by simp, hf⟩
  let u := D.point P - D.point x
  let v := D.point a - D.point x
  have hz : cross v v = 0 := by simp [cross, mul_comm]
  rcases lt_trichotomy (cross v u) 0 with h | h | h
  · refine ⟨-crossLinear v,?_,?_⟩
    · change -cross v v ≤ 0
      rw [hz,neg_zero]
    · change 0 < -cross v u
      exact neg_pos.mpr h
  · obtain ⟨f,hf⟩ := positive_projection_D hU
    have hc : cross u v = 0 := by unfold cross at *; linarith
    obtain ⟨t,ht,he⟩ := cross_zero_opposite D hxP ha hne.symm hc
    refine ⟨f,?_,hf⟩
    rw [he, map_smul, smul_eq_mul]
    exact (mul_neg_of_neg_of_pos ht hf).le
  · exact ⟨crossLinear v,hz.le,h⟩

/-- When the edge xP is subdivided by y, the vector from x to P is a
valid split direction. For 0 < t < 1 the split point lies in the open segment. -/
lemma subdivide_direction {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
    (D : StraightLineDrawing G) {x y P : V} (hxP : G.Adj x P)
    (hxy : x ≠ y) (hPy : P ≠ y)
    (hx : ∀ a, H.Adj x a → a ≠ y → G.Adj x a)
    (hy : ∀ a, H.Adj y a → a ≠ x → a = P)
    (hno : ¬ H.Adj x P) :
    SplitDirection H (fun a => if a = y then D.point x else D.point a)
      x y (D.point P - D.point x) := by
  intro a b ha hb hay hbx _
  have hold : DrawingCell G x a := ha.imp_right fun h => hx a h hay
  have hne : a ≠ P := by
    intro he
    subst a
    exact ha.elim hxP.ne hno
  obtain ⟨f,hfa,hf⟩ := separate_D D hxP hold hne
  refine ⟨f,?_,?_,hf⟩
  · simpa only [if_neg hay, if_neg hxy] using hfa
  · rcases hb with rfl | hb
    · simp [hxy]
    · rw [hy b hb hbx]
      simpa only [if_neg hPy, if_neg hxy] using hf.le

end Lax366914Proofs.Geo
