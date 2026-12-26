import Lax512824Proofs.GeoRoles.WinBaseCount
import Lax512824Proofs.GeoRoles.WinBoxSteps

/-! Read each legal continuation from the list of base arcs and the gap leaving a pick. -/
namespace Lax512824Proofs.GeoRoles.WinnerReview
open Lax512824Proofs.GeoRoles.DrawingReview

theorem from_base (f : Matrix) (x : Base) (z : Role) :
    (br x,z) ∈ f.diagram.arcs ↔
      (∃ y, (x,y) ∈ f.baseEdges ∧ z = br y) ∨
        (.site (.base x),z) ∈ f.diagram.links.flatMap gapEdges := by
  simp [Diagram.arcs, br, boxEdges, List.mem_flatMap, eq_comm]
  apply or_congr_left
  constructor
  · rintro ⟨a,b,h,rfl,hz⟩
    exact ⟨b,h,hz⟩
  · rintro ⟨b,h,hz⟩
    exact ⟨x,b,h,rfl,hz⟩

private theorem nonsource (x : Base) (np : ∀ o, x ≠ .pick o) : ¬ GapSource (.base x) := by
  cases x <;> first | exact id | exact fun _ => np _ rfl

theorem ordinary (f : Matrix) {x : Base} (np : ∀ o, x ≠ .pick o) (z : Role) :
    (br x,z) ∈ f.diagram.arcs ↔ ∃ y, (x,y) ∈ f.baseEdges ∧ z = br y := by
  rw [from_base, site_gap_out]
  refine or_iff_left ?_
  rintro ⟨t, h, _⟩
  obtain ⟨o,_,ho⟩ := List.mem_flatMap.mp h
  have hh : GapSource (.base x) := (gap_kinds f.order f.diagram.boxes o _ ho).1
  exact nonsource x np hh

theorem base_arc_unique (f : Matrix) {x y : Base} (nf : ∀ v, x ≠ .fork v)
    (nc : ∀ j, x ≠ .clause j) (np : ∀ o, x ≠ .pick o)
    (ha : (x,y) ∈ f.baseEdges) (z : Role) :
    (br x,z) ∈ f.diagram.arcs ↔ z = br y := by
  rw [ordinary f np]
  constructor
  · rintro ⟨b,hb,rfl⟩
    rw [base_unique f nf nc hb ha]
  · exact fun h => ⟨y,ha,h⟩

end Lax512824Proofs.GeoRoles.WinnerReview
