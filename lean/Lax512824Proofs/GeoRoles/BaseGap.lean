import Lax512824Proofs.GeoRoles.BaseSep
import Lax512824Proofs.GeoRoles.Halves
import Lax512824Proofs.GeoRoles.Boxes

/-! The tangent at the base end of a leg supports both the leg and
the base drawing, on opposite sides. For a box we use the tangent of
its horizontal return. The entire box lies strictly below that line. -/
namespace Lax512824Proofs.GeoRoles.DrawingReview

private theorem tangent_diff (i : Nat) (p : Point) :
    secant i i p = p.2 - (parabola i).2 -
      ((i : Int) + i) * (p.1 - (parabola i).1) := by
  have h : secant i i (parabola i) = 0 := by simp [secant_eval]
  unfold secant score at h ⊢
  grind

private theorem above {f : Matrix} {a : Base} (ha : a ∈ f.order) (i : Nat) :
    0 ≤ secant i i ((br a).point f.order) ∧
    (secant i i ((br a).point f.order) = 0 → f.order.idxOf a = i) := by
  rw [base_point ha]
  exact tangent_min i _

private theorem box_below {f : Matrix} {c : Box} (hc : c ∈ f.diagram.boxes) (i : Part) :
    secant (leftRank f.order c.horiz) (leftRank f.order c.horiz)
      ((xr c i).point f.order) < 0 := by
  obtain ⟨_,hh,_,hlt,_⟩ := (box_iff f c.vert c.horiz).mp hc
  let k := leftRank f.order c.horiz
  let p := (xr c i).point f.order
  have hk : 1 ≤ k := (a1 f c.horiz hh).2.2.1
  have off := offsets f.order c i
  have hx : 12 ≤ p.1 - (parabola k).1 := by
    have bound : (parabola k).1 + 16 ≤ (centre f.order c).1 := by
      simp only [k, centre, parabola, Int.ofNat_eq_natCast]
      omega
    unfold p
    omega
  have hy : p.2 - (parabola k).2 ≤ 4 := by
    change p.2 - (centre f.order c).2 ≤ 4
    unfold p
    omega
  have hm : ((k : Int) + k) * 12 ≤ ((k : Int) + k) * (p.1 - (parabola k).1) :=
    Int.mul_le_mul_of_nonneg_left hx (by omega)
  change secant k k p < 0
  rw [tangent_diff]
  omega

theorem base_box {f : Matrix} {a b : Base} {c : Box} {i j : Part}
    (hab : BaseSide f a b) (hc : c ∈ f.diagram.boxes) :
    Apart f.order (br a) (br b) (xr c i) (xr c j) := by
  let k := leftRank f.order c.horiz
  have ha := (above hab.members.1 k).1
  have hb := (above hab.members.2 k).1
  have hi : secant k k ((xr c i).point f.order) < 0 := box_below hc i
  have hj : secant k k ((xr c j).point f.order) < 0 := box_below hc j
  apply Apart.swap
  refine ⟨-((k : Int) + k), 1, ?_⟩
  unfold secant at ha hb hi hj
  omega

private def tangentRank (r : Order) (o : Occ) : Leg → Nat
  | .horizontal => leftRank r o
  | .vertical => rightRank r o

private theorem leg_below {r : Order} {o : Occ} {l : Leg} {p : Point}
    (hpos : 1 ≤ leftRank r o) (h : onLeg r o l p) :
    let k := tangentRank r o l
    secant k k p ≤ 0 ∧ (secant k k p = 0 → p = parabola k) := by
  cases l <;> simp only [onLeg, tangentRank] at h ⊢
  · let k := leftRank r o
    have hm : 0 ≤ ((k : Int) + k) * (p.1 - (parabola k).1) :=
      Int.mul_nonneg (by omega) (Int.sub_nonneg.mpr h.2.1)
    change secant k k p ≤ 0 ∧ (secant k k p = 0 → p = parabola k)
    rw [tangent_diff]
    rw [show p.2 = (parabola k).2 from h.1]
    refine ⟨by omega, fun he => Prod.ext ?_ h.1⟩
    refine Classical.byContradiction fun hn => ?_
    have hx : (parabola k).1 ≤ p.1 := h.2.1
    have hk : 1 ≤ k := hpos
    have hp : 0 < ((k : Int) + k) * (p.1 - (parabola k).1) :=
      Int.mul_pos (by omega) (by omega)
    omega
  · rw [tangent_diff]
    simp only [h.1, Int.sub_self, Int.mul_zero, Int.sub_zero]
    exact ⟨by omega, fun he => Prod.ext h.1 (by omega)⟩

private theorem compare_half {f : Matrix} {o : Occ} {l : Leg} {x y z : Role} {a : Base}
    (ord : Ordered f) (hh : Half f o l x y) (hz : z = x ∨ z = y)
    (ha : a ∈ f.order) (hne : br a ≠ z) :
    let k := tangentRank f.order o l
    score (-((k : Int) + k)) 1 (z.point f.order) <
    score (-((k : Int) + k)) 1 ((br a).point f.order) := by
  let k := tangentRank f.order o l
  have onz := (ord o hh.1 l).1 z (hh.mem hz)
  obtain ⟨h₁,eq₁⟩ := leg_below (a1 f o hh.1).2.2.1 onz
  obtain ⟨h₂,eq₂⟩ := above ha k
  have strict : secant k k (z.point f.order) < secant k k ((br a).point f.order) := by
    change secant k k (z.point f.order) ≤ 0 at h₁
    refine Classical.byContradiction fun he => ?_
    have hr : f.order.idxOf a = k := eq₂ (by omega)
    have hz0 : secant k k (z.point f.order) = 0 := by omega
    have heq : z.point f.order = parabola (f.order.idxOf a) := by
      rw [hr]
      exact eq₁ hz0
    cases l <;> exact hne (half_at_base ord hh hz ha hr heq).symm
  unfold secant at strict
  exact Int.lt_of_add_lt_add_right strict

theorem base_half {f : Matrix} {a b : Base} {o : Occ} {l : Leg} {x y : Role}
    (ord : Ordered f) (hab : BaseSide f a b) (hh : Half f o l x y)
    (hs : Separate (br a) (br b) x y) : Apart f.order (br a) (br b) x y := by
  let k := tangentRank f.order o l
  apply Apart.swap
  exact ⟨-((k : Int) + k), 1,
    compare_half ord hh (.inl rfl) hab.members.1 hs.1,
    compare_half ord hh (.inl rfl) hab.members.2 hs.2.2.1,
    compare_half ord hh (.inr rfl) hab.members.1 hs.2.1,
    compare_half ord hh (.inr rfl) hab.members.2 hs.2.2.2⟩

end Lax512824Proofs.GeoRoles.DrawingReview
