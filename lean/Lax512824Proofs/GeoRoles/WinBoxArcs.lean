import Lax512824Proofs.GeoRoles.WinBoxSteps

/-! Exact exits of each of the nine parts of the crossing. -/
namespace Lax512824Proofs.GeoRoles.WinnerReview
open Lax512824Proofs.GeoRoles.DrawingReview

theorem box_out (f : Matrix) {c : Box} (hc : c ∈ f.diagram.boxes) (i : Part) (y : Role) :
    (xr c i, y) ∈ f.diagram.arcs ↔
      (∃ j, (i,j) ∈ Part.edges ∧ y = xr c j) ∨
      (xr c i, y) ∈ f.diagram.links.flatMap gapEdges := by
  rw [Diagram.arcs, List.mem_append, List.mem_append, box_exit_iff]
  simp [xr, hc]

private theorem inside (f : Matrix) {c : Box} (hc : c ∈ f.diagram.boxes)
    (i : Part) (hi : ¬ GapSource (.box c i)) (y : Role) :
    (xr c i, y) ∈ f.diagram.arcs ↔ ∃ j, (i,j) ∈ Part.edges ∧ y = xr c j := by
  rw [box_out f hc, site_gap_out]
  refine ⟨fun h => h.elim id ?_, Or.inl⟩
  rintro ⟨t, ht, _⟩
  obtain ⟨o, _, h⟩ := List.mem_flatMap.mp ht
  exact (hi (gap_kinds f.order f.diagram.boxes o _ h).1).elim

theorem entry_arcs (f : Matrix) {c : Box} (hc : c ∈ f.diagram.boxes) (l : Leg) (y : Role) :
    (xr c (entry l), y) ∈ f.diagram.arcs ↔ y = xr c .m := by
  rw [inside f hc _ (by cases l <;> exact id)]
  cases l <;> simp [entry, Part.edges]

theorem merge_arcs (f : Matrix) {c : Box} (hc : c ∈ f.diagram.boxes) (y : Role) :
    (xr c .m, y) ∈ f.diagram.arcs ↔ y = xr c .z := by
  rw [inside f hc _ id]
  simp [Part.edges]

theorem center_arcs (f : Matrix) {c : Box} (hc : c ∈ f.diagram.boxes) (y : Role) :
    (xr c .z, y) ∈ f.diagram.arcs ↔ y = xr c .d := by
  rw [inside f hc _ id]
  simp [Part.edges]

theorem fork_arcs (f : Matrix) {c : Box} (hc : c ∈ f.diagram.boxes) (l : Leg) (y : Role) :
    (xr c .d, y) ∈ f.diagram.arcs ↔ y = xr c (exitPort l) ∨ y = xr c (exitPort (other l)) := by
  rw [inside f hc _ id]
  cases l <;> simp [exitPort, other, Part.edges, or_and_right, exists_or, or_comm]

theorem port_arcs (f : Matrix) {c : Box} (hc : c ∈ f.diagram.boxes) (l : Leg) {v : Site}
    (hg : (.box c (exitPort l),v) ∈ f.diagram.links) (y : Role) :
    (xr c (exitPort l), y) ∈ f.diagram.arcs ↔
      y = .mid (.box c (exitPort l)) v ∨ y = xr c (spur l) := by
  rw [box_out f hc, source_arc f hg, or_comm]
  cases l <;> simp [exitPort, spur, Part.edges]

theorem spur_arcs (f : Matrix) {c : Box} (hc : c ∈ f.diagram.boxes) (l : Leg) (y : Role) :
    (xr c (spur l), y) ∈ f.diagram.arcs ↔ y = xr c (entry (other l)) := by
  rw [inside f hc _ (by cases l <;> exact id)]
  cases l <;> simp [spur, other, entry, Part.edges]

end Lax512824Proofs.GeoRoles.WinnerReview
