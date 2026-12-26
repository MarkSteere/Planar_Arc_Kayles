import Lax512824Proofs.GeoRoles.RankDefs

/-!
The start and end of each gap lie on grid lines spaced four units apart.
Consequently integer division by two in the midpoint is exact.
-/
namespace Lax512824Proofs.GeoRoles.DrawingReview

private theorem parabola_grid (n : Nat) : grid (parabola n) := by
  simp only [grid, parabola, Nat.mul_assoc, Int.ofNat_eq_natCast]
  omega

private theorem site_grid (r : Order) (s : Site) (hs : GapSource s ∨ GapTarget s) :
    grid (s.point r) := by
  cases s with
  | base b =>
    cases b <;> first | exact parabola_grid _ | (exact ⟨rfl,rfl⟩)
  | bend o =>
    exact ⟨(parabola_grid _).1, (parabola_grid _).2⟩
  | box c part =>
    have h : grid (centre r c) := ⟨(parabola_grid _).1, (parabola_grid _).2⟩
    unfold grid at h
    cases part <;> simp only [GapSource, GapTarget, or_self] at hs <;> try contradiction
    all_goals
      simp only [grid, Site.point, Part.offset]
      split <;> split <;> omega

theorem c5 : ∀ f : Matrix, ∀ g ∈ f.diagram.links,
  let a := g.1.point f.order
  let b := g.2.point f.order
  let m := (Role.mid g.1 g.2).point f.order
  grid a ∧ grid b ∧ 2 * m.1 = a.1 + b.1 ∧ 2 * m.2 = a.2 + b.2 := by
  intro f g hg
  obtain ⟨o, _, ho⟩ := List.mem_flatMap.mp hg
  have hk := gap_kinds f.order f.diagram.boxes o g ho
  have ha := site_grid f.order g.1 (Or.inl hk.1)
  have hb := site_grid f.order g.2 (Or.inr hk.2)
  refine ⟨ha,hb,?_⟩
  simp only [grid] at ha hb
  simp only [Role.point, midpoint]
  omega

end Lax512824Proofs.GeoRoles.DrawingReview
