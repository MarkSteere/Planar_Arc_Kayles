import Lax512824Proofs.GeoRoles.InputIncidence
import Lax512824Proofs.GeoRoles.Degree

namespace Lax512824Proofs.GeoRoles
open Lax512824.Geography

/-- C3. Degree counts the incoming and outgoing arcs separately. -/
theorem degree_three (w : List Bool) (i : Fin (input w).n) :
    indegree (input w) i + outdegree (input w) i ≤ 3 :=
  Nat.le_trans (input_incidence w i) (role_degree w _)

end Lax512824Proofs.GeoRoles
