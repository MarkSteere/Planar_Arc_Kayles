import Lax512824Proofs.GT.Correct
import Lax512824Proofs.PrinterReview

namespace Lax512824Proofs
open GeoRoles

/-- The same program is used for valid and rejected headers. -/
theorem prints : PrinterReview.Prints :=
  ⟨GeoStream.program, fun w => (GeoStream.correct w).trans (PrinterProof.word_eq w)⟩

/-- The registered compiler supplies the time bound for the exact graph encoding. -/
theorem polynomial_printer :
    Nonempty (Turing.TM2ComputableInPolyTime id id (fun w => (build w).word)) :=
  PrinterReview.time_of_prints prints

/--
---
conclusion: Lax512824.Hardness.hard
assumptions:
  - Lax429075.GateCorrect.correct
---
The first turn marks the start. The signed formula is true exactly when
the player who then moves from the marked start loses. The reduction
outputs a graph of the required class on every word, including words
that are not signed formulas.
-/
theorem geography_hard :
    Lax512824.Hardness.HardOn Lax512824.Geography.OriginalClass
      (fun G => ¬ Lax512824.Geography.Winning G) :=
  with_winner polynomial_printer

end Lax512824Proofs
