import Lax512824Proofs.GeoRoles.GeoInput
import Lax512824Proofs.GeoRoles.Numbering

/-! Read the vertices and arcs of the existing Geography input as roles. -/
namespace Lax512824Proofs.GeoRoles

def vertexRoles (w : List Bool) : Fin (input w).n ≃ ListedRole w where
  toFun := roleAt w
  invFun := number w
  left_inv := number_roleAt w
  right_inv := roleAt_number w

theorem input_arc_iff (w : List Bool) (i j : Fin (input w).n) :
    (input w).arc i j ↔
      ((vertexRoles w i).val, (vertexRoles w j).val) ∈ (build w).arcs :=
  numbered_iff w i j

theorem input_start_role (w : List Bool) :
    (vertexRoles w (input w).start).val = (build w).roles[0]'(start_exists w) :=
  rfl

end Lax512824Proofs.GeoRoles
