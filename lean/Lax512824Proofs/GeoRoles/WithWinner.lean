import Lax512824Proofs.GeoRoles.WithClass
import Lax512824Proofs.GeoRoles.WinWords

namespace Lax512824Proofs.GeoRoles

/-- The only remaining obligation is polynomial time for the exact binary printer. -/
theorem with_winner
    (P : Nonempty (Turing.TM2ComputableInPolyTime id id (fun w => (build w).word))) :
    Lax512824.Hardness.HardOn Lax512824.Geography.OriginalClass
      (fun G => ¬ Lax512824.Geography.Winning G) :=
  with_class P WinnerReview.winner

end Lax512824Proofs.GeoRoles
