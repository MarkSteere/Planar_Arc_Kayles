import Lax512824Proofs.GeoRoles.PrintLists
import Lax512824Proofs.GeoRoles.BoxCounts
import Lax512824Proofs.GeoRoles.GapCounts

/-! Split adjacency by the two listed roles. A midpoint remembers both ends of its
gap. Between sites only base arcs and the internal arcs of one box can occur. -/
namespace Lax512824Proofs.GeoRoles.PrinterProof

private theorem base_listed {g : Diagram} {x : Base}
    (hx : Role.site (.base x) ∈ g.roles) : x ∈ g.order := by
  simpa [Diagram.roles, List.mem_flatMap, boxRoles] using hx

private theorem box_listed {g : Diagram} {c : Box} {left : Part}
    (hx : Role.site (.box c left) ∈ g.roles) : c ∈ g.boxes := by
  simp [Diagram.roles, List.mem_flatMap, boxRoles] at hx
  exact hx.1

private theorem mid_listed {g : Diagram} {a b : Site}
    (hx : Role.mid a b ∈ g.roles) : (a,b) ∈ g.links := by
  simpa [Diagram.roles, List.mem_flatMap, boxRoles] using hx

private theorem internal_box {g : Diagram} {c d : Box} {left right : Part}
    (hc : c ∈ g.boxes) :
    (c == d && Part.edges.contains (left,right)) = true ↔
      (Role.site (.box c left), Role.site (.box d right)) ∈ g.arcs := by
  rw [Diagram.arcs, List.mem_append, List.mem_append, box_exit_iff, site_gap_out]
  simp [hc]
  exact ⟨fun e => ⟨e.2,e.1.symm⟩, fun e => ⟨e.2.symm,e.1⟩⟩

theorem edge_of_base (f : Matrix)
    (hb : ∀ x ∈ f.order, ∀ y ∈ f.order,
      Printer.baseEdge f x y = true ↔ (x,y) ∈ f.baseEdges) :
    ∀ x ∈ f.diagram.roles, ∀ y ∈ f.diagram.roles,
      Printer.edge f x y = true ↔ (x,y) ∈ f.diagram.arcs := by
  intro x hx y hy
  cases x with
  | mid a b =>
    have h := mid_listed hx
    rw [Diagram.arcs, List.mem_append, mid_gap_out]
    cases y <;> simp [Printer.edge, h, boxEdges, List.mem_flatMap]
    exact eq_comm
  | site a =>
    cases y with
    | mid s t =>
      have h := mid_listed hy
      rw [Diagram.arcs, List.mem_append, site_gap_out]
      simp [Printer.edge, boxEdges, List.mem_flatMap]
      constructor
      · intro he
        subst s
        exact ⟨h,rfl⟩
      · rintro ⟨_, he⟩
        exact he.symm
    | site b =>
      cases a <;> cases b
      · rename_i x y
        rw [Printer.edge, hb x (base_listed hx) y (base_listed hy)]
        simp [Diagram.arcs, List.mem_flatMap, boxEdges, gapEdges]
        rfl
      case box.box => exact internal_box (box_listed hx)
      all_goals simp [Diagram.arcs, Printer.edge, List.mem_flatMap, boxEdges, gapEdges]

end Lax512824Proofs.GeoRoles.PrinterProof
