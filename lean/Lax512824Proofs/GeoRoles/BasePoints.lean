import Lax512824Proofs.GeoRoles.Separation
import Lax512824Proofs.GeoRoles.Ranks

/-! On a matrix every base role lies on the parabola. The only exception
in Site.point is badEnd, which belongs solely to the malformed input. -/
namespace Lax512824Proofs.GeoRoles.DrawingReview

private theorem not_bad {f : Matrix} : Base.badEnd ∉ f.order := by
  have branch (v : Nat) (s : Bool) : Base.badEnd ∉ f.branch v s := by
    simp [Matrix.branch]
    split
    · simp
    · generalize List.filter _ _ = xs
      cases xs <;> simp [separated]
  have block (j : Nat) : Base.badEnd ∉ f.block j := by
    simp [Matrix.block, Matrix.choices]
    intro _
    split
    · simp
    · cases f.row j <;> simp [separated]
  simp [Matrix.order, branch, block, bridgeList]

theorem base_point {f : Matrix} {a : Base} (ha : a ∈ f.order) :
    (br a).point f.order = parabola (f.order.idxOf a) := by
  cases a <;> first | rfl | exact (not_bad ha).elim

theorem base_inj {f : Matrix} {a b : Base} (ha : a ∈ f.order) (hb : b ∈ f.order)
    (e : (br a).point f.order = (br b).point f.order) : a = b := by
  rw [base_point ha, base_point hb] at e
  have h := congrArg Prod.fst e
  change (↑(16*f.order.idxOf a) : Int) = ↑(16*f.order.idxOf b) at h
  exact rank_inj ha hb (by omega)

theorem BaseSide.members {f : Matrix} {a b : Base} (h : BaseSide f a b) :
    a ∈ f.order ∧ b ∈ f.order := by
  rcases h with e | ⟨rfl, ha⟩
  · exact f.base_ends e
  · exact ⟨ha,ha⟩

end Lax512824Proofs.GeoRoles.DrawingReview
