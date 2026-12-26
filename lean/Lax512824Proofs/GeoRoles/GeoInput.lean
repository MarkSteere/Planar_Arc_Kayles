import Lax512824Proofs.GeoRoles.Drawing
import Lax512824.Geography

/-! Convert the numbered role graph to the existing Geography type.
The first role in the list is the designated start. -/
namespace Lax512824Proofs.GeoRoles

private theorem base_nonempty (f : Matrix) : 0 < f.order.length := by
  have hc : 0 < (f.selectors.flatMap f.block).length := by
    have hs : f.selectors ≠ [] := by
      simp [Matrix.selectors]
    cases he : f.selectors with
    | nil => exact (hs he).elim
    | cons j js => simp [Matrix.block]
  unfold Matrix.order
  simp only [List.length_append]
  omega

theorem start_exists (w : List Bool) : 0 < (build w).roles.length := by
  unfold build
  cases parse w with
  | none => decide
  | some f =>
    have h := base_nonempty f
    simp only [Diagram.roles, Matrix.diagram, List.length_append, List.length_map]
    omega

def input (w : Lax434930.PolynomialTime.Word) : Lax512824.Geography.Input where
  n := (build w).roles.length
  arc a b := (a.val, b.val) ∈ (build w).numbered
  start := ⟨0, start_exists w⟩

end Lax512824Proofs.GeoRoles
