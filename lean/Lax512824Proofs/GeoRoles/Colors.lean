import Lax512824Proofs.GeoRoles.BaseColors
import Lax512824Proofs.GeoRoles.LinkKinds

/-! The matrix arcs come from three lists. No assumption is made on the
matrix or on the header. The fallback has a single arc of opposite colors. -/
namespace Lax512824Proofs.GeoRoles

theorem Matrix.arc_colors (f : Matrix) (e : Role × Role) (he : e ∈ f.diagram.arcs) :
    e.1.square ≠ e.2.square := by
  rcases List.mem_append.mp he with old | gaps'
  · rcases List.mem_append.mp old with base | boxes
    · obtain ⟨⟨a,b⟩, hab, rfl⟩ := List.mem_map.mp base
      exact base_colors f (a,b) hab
    · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp boxes
      exact box_colors c e hc
  · obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp gaps'
    obtain ⟨o, _, ho⟩ := List.mem_flatMap.mp hg
    exact gap_colors f.order f.diagram.boxes o g ho e h

theorem arc_colors (w : List Bool) (e : Role × Role) (he : e ∈ (build w).arcs) :
    e.1.square ≠ e.2.square := by
  unfold build at he
  cases hw : parse w with
  | none =>
    rw [hw] at he
    have h : e ∈ invalid.arcs := he
    obtain rfl := List.mem_singleton.mp h
    decide
  | some f => rw [hw] at he; exact f.arc_colors e he

end Lax512824Proofs.GeoRoles
