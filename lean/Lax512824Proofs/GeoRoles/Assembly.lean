import Lax512824Proofs.GeoRoles.Encoding
import Lax512824.Hardness
import Lax783278Proofs.PositiveCNFHardness
import Lax434930Proofs.PolynomialComposition

namespace Lax512824Proofs.GeoRoles

/-- The three remaining obligations imply the exact Geography hardness claim.
The printer acts on the output of the signed-CNF reduction. Both the class
and the winner equivalence must hold for every word, including malformed ones. -/
theorem assemble
    (P : Nonempty (Turing.TM2ComputableInPolyTime id id (fun w => (build w).word)))
    (C : ∀ w, Lax512824.Geography.OriginalClass (input w))
    (W : ∀ w, w ∈ Lax783278Proofs.Byskov.signedLanguage ↔
      ¬ Lax512824.Geography.Winning (input w)) :
    Lax512824.Hardness.HardOn Lax512824.Geography.OriginalClass
      (fun G => ¬ Lax512824.Geography.Winning G) := by
  intro A hA
  obtain ⟨f, ⟨tf⟩, hf⟩ := Lax783278Proofs.signedCNF_hard A hA
  obtain ⟨tp⟩ := P
  refine ⟨(fun w => (build w).word) ∘ f,
    Lax434930Proofs.PolynomialComposition.comp tf tp, ?_⟩
  intro w
  exact ⟨input (f w), word_eq (f w), C (f w), (hf w).trans (W (f w))⟩

end Lax512824Proofs.GeoRoles
