import Lax512824Proofs.GeoRoles.Assembly
import Lax512824Proofs.GeoRoles.InputClass

namespace Lax512824Proofs.GeoRoles

/-- Supply the graph class proof to the unchanged conditional assembly. -/
theorem with_class
    (P : Nonempty (Turing.TM2ComputableInPolyTime id id (fun w => (build w).word)))
    (W : ∀ w, w ∈ Lax783278Proofs.Byskov.signedLanguage ↔
      ¬ Lax512824.Geography.Winning (input w)) :
    Lax512824.Hardness.HardOn Lax512824.Geography.OriginalClass
      (fun G => ¬ Lax512824.Geography.Winning G) :=
  assemble P original_class W

end Lax512824Proofs.GeoRoles
