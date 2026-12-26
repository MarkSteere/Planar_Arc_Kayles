import Lax512824Proofs.GeoRoles.InputDrawing
import Lax512824Proofs.GeoRoles.InputColors
import Lax512824Proofs.GeoRoles.InputDegree

namespace Lax512824Proofs.GeoRoles
open Lax512824.Geography

/-- C. Every output lies in the required graph class. -/
theorem original_class (w : List Bool) : OriginalClass (input w) := by
  obtain ⟨D, _⟩ := drawing w
  exact ⟨⟨D⟩, ⟨_, two_colors w⟩, degree_three w⟩

end Lax512824Proofs.GeoRoles
