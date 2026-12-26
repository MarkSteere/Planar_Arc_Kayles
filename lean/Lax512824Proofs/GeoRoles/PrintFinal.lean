import Lax512824Proofs.GeoRoles.PrintEdgeCases
import Lax512824Proofs.GeoRoles.PrintBranch
import Lax512824Proofs.GeoRoles.PrintSelect

/-! Every ordered pair printed is a pair of listed roles. Compare the output in three
pieces, the length, the marked start and the square array of directed arc bits. -/
namespace Lax512824Proofs.GeoRoles.PrinterProof

theorem edge_iff (f : Matrix) :
    ∀ x ∈ f.diagram.roles, ∀ y ∈ f.diagram.roles,
      Printer.edge f x y = true ↔ (x,y) ∈ f.diagram.arcs := by
  apply edge_of_base
  intro x hx y hy
  cases h : variableBase x with
  | true => exact branch_edge f x y hx hy h
  | false => exact selector_edge f x y hx hy h

theorem emit_eq (f : Matrix) : Printer.emit f = byRole f.diagram := by
  unfold Printer.emit byRole
  rw [roles_eq, start_eq]
  dsimp only
  simp only [← List.map_eq_flatMap]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Option.some.injEq]
    exact eq_comm
  · rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro x hx
    apply List.map_congr_left
    intro y hy
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem, edge_iff f x hx y hy]

/-- The rejected header is the fixed nine-bit word. The matrix case uses all three
pieces of the output, in the role order of the original construction. -/
theorem word_eq (w : List Bool) : Printer.word w = byRole (build w) := by
  unfold Printer.word build
  cases parse w with
  | none => rfl
  | some f => exact emit_eq f

end Lax512824Proofs.GeoRoles.PrinterProof
