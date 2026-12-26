import Lax512824Proofs.GeoRoles.Separation
import Lax68.Planar

/-! An integer separator is a real linear functional after casting.
Its value on each segment stays between the two endpoint values. -/
namespace Lax512824Proofs.GeoRoles.DrawingReview

def loc (r : Order) (x : Role) : ℝ × ℝ :=
  let p := x.point r
  ((p.1 : ℝ), (p.2 : ℝ))

theorem loc_inj {r : Order} {x y : Role} (h : loc r x = loc r y) :
    x.point r = y.point r := by
  exact Prod.ext (Int.cast_inj.mp (congrArg Prod.fst h))
    (Int.cast_inj.mp (congrArg Prod.snd h))

private def form (u v : Int) : ℝ × ℝ →ₗ[ℝ] ℝ :=
  (u : ℝ) • LinearMap.fst ℝ ℝ ℝ + (v : ℝ) • LinearMap.snd ℝ ℝ ℝ

private theorem form_loc (u v : Int) (r : Order) (x : Role) :
    form u v (loc r x) = (score u v (x.point r) : ℝ) := by
  simp [form, loc, score]

private theorem between_scores (F : ℝ × ℝ →ₗ[ℝ] ℝ) {a b p : ℝ × ℝ}
    (hp : p ∈ segment ℝ a b) :
    min (F a) (F b) ≤ F p ∧ F p ≤ max (F a) (F b) := by
  obtain ⟨s,t,hs,ht,one,rfl⟩ := hp
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  constructor
  · have h := add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left (F a) (F b)) hs)
      (mul_le_mul_of_nonneg_left (min_le_right (F a) (F b)) ht)
    rwa [← add_mul, one, one_mul] at h
  · have h := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left (F a) (F b)) hs)
      (mul_le_mul_of_nonneg_left (le_max_right (F a) (F b)) ht)
    rwa [← add_mul, one, one_mul] at h

theorem real_apart {r : Order} {x y z t : Role} (h : Apart r x y z t) :
    Disjoint (segment ℝ (loc r x) (loc r y)) (segment ℝ (loc r z) (loc r t)) := by
  obtain ⟨u,v,hxz,hxt,hyz,hyt⟩ := h
  apply Set.disjoint_left.mpr
  intro p hp hq
  have le := (between_scores (form u v) hq).1.trans (between_scores (form u v) hp).2
  apply (not_lt.mpr le)
  simp only [form_loc, max_lt_iff, lt_min_iff, Int.cast_lt]
  exact ⟨⟨hxz,hyz⟩,⟨hxt,hyt⟩⟩

end Lax512824Proofs.GeoRoles.DrawingReview
