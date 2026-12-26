import Lax512824Proofs.GeoRoles.Perpendicular
import Lax512824Proofs.GeoRoles.Chords
import Lax512824Proofs.GeoRoles.BaseGap
import Lax512824Proofs.GeoRoles.HalfBox
import Lax512824Proofs.GeoRoles.Clearance
import Lax512824Proofs.GeoRoles.LegSpacing
import Lax512824Proofs.GeoRoles.LegGrid

/-!
Assemble the separation proof on the actual arc list, then prove that no
third vertex lies on an edge and that the drawing is injective. The only
zero-length pairs used for separation are single base points.
-/
namespace Lax512824Proofs.GeoRoles.DrawingReview

private inductive Piece (f : Matrix) : Role → Role → Prop where
  | base {a b : Base} : BaseSide f a b → Piece f (br a) (br b)
  | box {c : Box} {i j : Part} : c ∈ f.diagram.boxes → (i,j) ∈ Part.edges →
      Piece f (xr c i) (xr c j)
  | gap {o : Occ} {l : Leg} {x y : Role} : Half f o l x y → Piece f x y

private theorem arc_piece {f : Matrix} {x y : Role}
    (h : (x,y) ∈ f.diagram.arcs) : Piece f x y := by
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with hb | hx
    · obtain ⟨⟨a,b⟩,he,h⟩ := List.mem_map.mp hb
      cases h
      exact .base (.inl he)
    · obtain ⟨c,hc,he⟩ := List.mem_flatMap.mp hx
      obtain ⟨⟨i,j⟩,hij,h⟩ := List.mem_map.mp he
      cases h
      exact .box hc hij
  · obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp h
    obtain ⟨o,ho,hg'⟩ := List.mem_flatMap.mp hg
    change g ∈ gaps f.order f.diagram.boxes o at hg'
    rw [c1 f o ho] at hg'
    have aux (l : Leg) (hl : g ∈ legGaps f o l) : Piece f x y :=
      .gap (o := o) (l := l) ⟨ho,g,hl,he⟩
    split at hg'
    · exact (List.mem_append.mp hg').elim (aux .horizontal) (aux .vertical)
    · exact (List.mem_append.mp hg').elim (aux .vertical) (aux .horizontal)

private theorem pieces_apart {f : Matrix} {x y z t : Role}
    (ha : Piece f x y) (hb : Piece f z t) (h : Separate x y z t) :
    Apart f.order x y z t := by
  have ord : Ordered f := c4 f
  cases ha <;> cases hb
  · exact base_base (d2 f) (by assumption) (by assumption) h
  · exact base_box (by assumption) (by assumption)
  · exact base_half ord (by assumption) (by assumption) h
  · exact Apart.swap (base_box (by assumption) (by assumption))
  · apply box_box <;> assumption
  · exact Apart.swap (half_box ord (by assumption) (by assumption) h.swap)
  · exact Apart.swap (base_half ord (by assumption) (by assumption) h.swap)
  · exact half_box ord (by assumption) (by assumption) h
  · exact half_half ord (by assumption) (by assumption) h

theorem matrix_edges (f : Matrix) : EdgesClear f :=
  fun _ _ _ _ h k => pieces_apart (arc_piece h) (arc_piece k)

theorem matrix_points (f : Matrix) : PointsClear f := by
  apply clear_points (matrix_edges f)
  intro x y b h hb hx hy
  exact pieces_apart (arc_piece h) (.base (.inr ⟨rfl,hb⟩)) ⟨hx,hx,hy,hy⟩

/-- The fallback graph has a single edge, so the two disjointness
conditions are vacuous. Its two vertices have different x coordinates. -/
theorem word_edges (w : List Bool) {x y z t : Role}
    (h : (x,y) ∈ (build w).arcs) (k : (z,t) ∈ (build w).arcs)
    (sep : Separate x y z t) : Apart (build w).order x y z t := by
  revert h k
  unfold build
  cases parse w <;> intro h k
  case none =>
    simp [invalid, Diagram.arcs] at h k
    exact (sep.1 (h.1.trans k.1.symm)).elim
  case some f => exact matrix_edges f _ _ _ _ h k sep

theorem word_points (w : List Bool) {x y z : Role}
    (h : (x,y) ∈ (build w).arcs) (hz : z ∈ (build w).roles)
    (hx : x ≠ z) (hy : y ≠ z) : Apart (build w).order x y z z := by
  revert h hz
  unfold build
  cases parse w <;> intro h hz
  case none =>
    simp [invalid, Diagram.arcs, Diagram.roles] at h hz
    grind
  case some f => exact matrix_points f _ _ _ h hz hx hy

theorem word_injective (w : List Bool) {x y : Role}
    (hx : x ∈ (build w).roles) (hy : y ∈ (build w).roles)
    (he : x.point (build w).order = y.point (build w).order) : x = y := by
  revert hx hy he
  unfold build
  cases parse w <;> intro hx hy he
  case none =>
    simp [invalid, Diagram.roles] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | rfl | revert he; decide
  case some f => exact draw_inj (matrix_points f) hx hy he

end Lax512824Proofs.GeoRoles.DrawingReview
