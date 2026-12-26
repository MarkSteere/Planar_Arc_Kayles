import Lax512824Proofs.GeoRoles.LegPositions
import Lax512824Proofs.GeoRoles.LegTrack

/-! Spacing along a complete leg, including both ends and all midpoints. -/
namespace Lax512824Proofs.GeoRoles.DrawingReview

theorem c4 : ∀ f : Matrix, ∀ o ∈ f.occurrences, ∀ l : Leg,
  (∀ x ∈ track f o l, onLeg f.order o l (x.point f.order)) ∧
  (track f o l).Pairwise (fun a b =>
    travel f.order o l a + 4 ≤ travel f.order o l b) ∧
  (∀ p ∈ ports f o l,
    travel f.order o l (.site p.2) = travel f.order o l (.site p.1) + 8) := by
  intro f o ho l
  obtain ⟨ha,hb,hab,h₁,h₂⟩ := limits l (a1 f o ho).2.2.2.1
  have eight (p : Passage) (hp : p ∈ ports f o l) :
      travel f.order o l (.site p.2) = travel f.order o l (.site p.1) + 8 := by
    obtain ⟨_,_,_,_,h₃,h₄⟩ := port_position f o ho l p hp
    omega
  rw [← and_assoc]
  refine ⟨through_spacing ha hb hab ?_ ?_,eight⟩
  · intro p hp
    obtain ⟨hl,hr,hu,hv,h₃,h₄⟩ := port_position f o ho l p hp
    refine ⟨hu,hv,?_,?_,eight p hp⟩
    all_goals
      have lo := axis_gap l hl
      have hi := axis_gap l hr
      simp only [h₁,h₂,h₃,h₄]
      unfold oriented
      split <;> omega
  · refine List.Pairwise.imp_of_mem ?_ (port_order f o l)
    intro p q hp hq h
    obtain ⟨_,_,_,_,_,hout⟩ := port_position f o ho l p hp
    obtain ⟨_,_,_,_,hin,_⟩ := port_position f o ho l q hq
    have between := oriented_gap (l := l) h
    omega

end Lax512824Proofs.GeoRoles.DrawingReview
