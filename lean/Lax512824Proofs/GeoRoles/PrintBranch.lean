import Lax512824Proofs.GeoRoles.PrintBranchMarker

/-! The base adjacency test for every source in a variable ring. -/
namespace Lax512824Proofs.GeoRoles.PrinterProof
open Lax512824Proofs.GeoRoles.Printer Lax512824Proofs.GeoRoles.WinnerReview

private theorem fixed_edge {f : Matrix} {x y z : Base}
    (nf : ∀ v, x ≠ .fork v) (nc : ∀ j, x ≠ .clause j)
    (ha : (x,z) ∈ f.baseEdges) (ht : baseEdge f x y = true ↔ y = z) :
    baseEdge f x y = true ↔ (x,y) ∈ f.baseEdges :=
  ht.trans ⟨fun h => h.symm ▸ ha, fun h => base_unique f nf nc h ha⟩

private theorem after_step {f : Matrix} {v : Nat} (hv : v ∈ f.variables)
    {e : Base × Base}
    (h : e ∈ steps ([Base.merge v] ++ bridgeList v ++ [f.following v])) :
    e ∈ f.baseEdges :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨v,hv,List.mem_append_right _ h⟩)

theorem branch_edge (f : Matrix) (x y : Base) (hx : x ∈ f.order) (hy : y ∈ f.order)
    (hv : variableBase x = true) : Printer.baseEdge f x y = true ↔ (x,y) ∈ f.baseEdges := by
  have hi := branch_info hx
  cases x with
  | fork v => exact branch_fork hi hy
  | lead v p => exact branch_lead p hi.1 hi.2 hy
  | marker o => exact branch_marker hi hy
  | between t =>
    apply fixed_edge (by simp) (by simp) hi.2
    cases y <;> simp [baseEdge] <;> exact eq_comm
  | spare v p =>
    apply fixed_edge (z := .merge v) (by simp) (by simp)
    · apply side_step hi.1 p
      rw [branch_rows hi.1,hi.2]
      split <;> simp [squares, steps]
    · cases y <;> simp [baseEdge] <;> exact eq_comm
  | merge v =>
    by_cases he : v % 2 = 1
    · apply fixed_edge (z := .bridge v) (by simp) (by simp)
      · apply after_step hi
        simp [bridgeList, he, steps]
      · simp [baseEdge, he]
    · apply fixed_edge (z := f.following v) (by simp) (by simp)
      · apply after_step hi
        simp [bridgeList, he, steps]
      · simp [baseEdge, he, afterMerge, Matrix.following]
  | bridge v =>
    apply fixed_edge (z := f.following v) (by simp) (by simp)
    · apply after_step hi.1
      simp [bridgeList, hi.2, steps]
    · simp [baseEdge, afterMerge, Matrix.following]
  | _ => contradiction

end Lax512824Proofs.GeoRoles.PrinterProof
