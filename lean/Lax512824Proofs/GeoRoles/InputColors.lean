import Lax512824Proofs.GeoRoles.InputRoles
import Lax512824Proofs.GeoRoles.Colors

namespace Lax512824Proofs.GeoRoles

open Lax512824.Geography

/-- C2. The existing Boolean label of each role is the required color. -/
theorem two_colors (w : List Bool) :
    Bipartition (input w) (fun i => (vertexRoles w i).val.square) := by
  intro i j hij
  exact arc_colors w _ ((input_arc_iff w i j).mp hij)

end Lax512824Proofs.GeoRoles
