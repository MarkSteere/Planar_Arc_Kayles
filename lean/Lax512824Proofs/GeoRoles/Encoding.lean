import Lax512824Proofs.GeoRoles.GeoInput

namespace Lax512824Proofs.GeoRoles

private theorem index_list (n : Nat) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- The executable printer uses the exact start bits and directed matrix
of the original game definition, including on unrecognized words. -/
theorem word_eq (w : Lax434930.PolynomialTime.Word) :
    Lax512824.Geography.word (input w) = (build w).word := by
  unfold Lax512824.Geography.word Diagram.word
  simp only [input, index_list, List.map_map, Function.comp_def, List.flatMap_map]
  apply congrArg₂ List.append
  · apply congrArg (List.append _)
    apply List.map_congr_left
    intro a _
    apply Bool.eq_iff_iff.mpr
    simp [Fin.ext_iff]
  · apply List.flatMap_congr
    intro a _
    apply List.map_congr_left
    intro b _
    apply Bool.eq_iff_iff.mpr
    simp [List.mem_map, List.mem_filter]
    exact @decide_eq_true_iff _ (Classical.propDecidable _)

end Lax512824Proofs.GeoRoles
