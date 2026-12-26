import Lax512824Proofs.GeoRoles.PrintScanBase
import Lax512824Proofs.GeoRoles.PrintGap
import Lax512824Proofs.GeoRoles.WinVar

/-! The same lists in the same order, including the first role when there are no rounds. -/
namespace Lax512824Proofs.GeoRoles.PrinterProof

private theorem horizontal_scan (f : Matrix) (v : Occ) (hv : v ∈ f.occurrences)
    (xs : List Occ) (hx : ∀ x ∈ xs, x ∈ f.occurrences) :
    (xs.flatMap fun h => if Printer.crossing v h then [Box.mk v h] else []) =
      (xs.filter (crosses f.order v)).map (Box.mk v) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ht := ih (fun x h => hx x (List.mem_cons_of_mem a h))
    rw [List.flatMap_cons, ht, s1 f v hv a (hx a (by simp)), List.filter_cons]
    cases crosses f.order v a <;> rfl

theorem boxes_eq (f : Matrix) : Printer.boxes f = f.diagram.boxes := by
  unfold Printer.boxes
  rw [occ_eq]
  change _ = crossings f.order f.occurrences
  unfold crossings
  dsimp only
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro v hv
  exact horizontal_scan f v hv _ (fun _ h => h)

theorem roles_eq (f : Matrix) : Printer.roles f = f.diagram.roles := by
  rw [Printer.roles, base_eq, boxes_eq, occ_eq, links_eq, Diagram.roles]
  simp only [List.map_eq_flatMap]
  rfl

theorem start_eq (f : Matrix) : f.diagram.roles.head? = some (Printer.start f) := by
  rw [WinnerReview.first_station]
  cases e : f.rounds <;> simp [WinnerReview.station, Printer.start, e]

end Lax512824Proofs.GeoRoles.PrinterProof
