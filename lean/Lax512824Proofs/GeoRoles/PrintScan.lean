import Lax512824Proofs.GeoRoles.PrinterBase

/-!
Forward scans enumerate the selected coordinates in increasing order.
In a backward scan the order of both the blocks and their entries reverses.
-/

namespace Lax512824Proofs.GeoRoles.PrinterProof
open Lax512824Proofs.GeoRoles.Printer

theorem scan_rev {α : Type} (n : Nat) (visit : Nat → List α) :
    scan n true visit = (List.range n).reverse.flatMap visit := by
  have h : (List.range n).map (fun i => n - (i+1)) = (List.range n).reverse := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
    omega
  rw [← h, List.flatMap_map]
  rfl

theorem scan_hits {α : Type} (n : Nat) (p : Nat → Bool) (a : Nat → α) :
    scan n false (fun j => if p j then [a j] else []) =
      ((List.range n).filter p).map a := by
  change ((List.range n).flatMap fun j => if p j then [a j] else []) = _
  generalize List.range n = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih]

theorem cols_eq (f : Matrix) (j : Nat) : cols f false j = f.row j :=
  scan_hits _ (hit f j) (fun c => (⟨j, c⟩ : Occ))

theorem rows_eq (f : Matrix) (c : Nat) : rows f false c =
    ((List.range f.count).filter (fun j => hit f j c)).map (fun j => ⟨j,c⟩) :=
  scan_hits _ (fun j => hit f j c) (fun j => (⟨j, c⟩ : Occ))

theorem cols_rev (f : Matrix) (j : Nat) : cols f true j = (cols f false j).reverse := by
  unfold cols
  rw [scan_rev]
  change _ = ((List.range (4 * f.rounds)).flatMap fun c =>
    if hit f j c then [(⟨j,c⟩ : Occ)] else []).reverse
  rw [List.reverse_flatMap]
  congr 1
  funext c
  cases h : hit f j c <;> simp [h]

theorem rows_rev (f : Matrix) (c : Nat) : rows f true c = (rows f false c).reverse := by
  unfold rows
  rw [scan_rev]
  change _ = ((List.range f.count).flatMap fun j =>
    if hit f j c then [(⟨j,c⟩ : Occ)] else []).reverse
  rw [List.reverse_flatMap]
  congr 1
  funext j
  cases h : hit f j c <;> simp [h]

theorem occ_eq (f : Matrix) : Printer.occurrences f false = f.occurrences := by
  change (List.range f.count).flatMap (cols f false) = _
  rw [funext (cols_eq f)]
  rfl

theorem occ_rev (f : Matrix) : Printer.occurrences f true = f.occurrences.reverse := by
  unfold Printer.occurrences Matrix.occurrences
  rw [scan_rev, List.reverse_flatMap]
  congr 1
  funext j
  rw [cols_rev, cols_eq]
  rfl

theorem by_col_rev (f : Matrix) : Printer.byColumn f true =
    (Printer.byColumn f false).reverse := by
  change scan (4 * f.rounds) true (rows f true) =
    ((List.range (4 * f.rounds)).flatMap (rows f false)).reverse
  rw [scan_rev, List.reverse_flatMap]
  congr 1
  exact funext (rows_rev f)

/-- A fixed column contributes at most the selected bit of each row.
The column bound prevents the address from spilling into the next row. -/
theorem column_eq (f : Matrix) (c : Nat) (hc : c < 4 * f.rounds) :
    rows f false c = f.occurrences.filter (fun o => o.col == c) := by
  change ((List.range f.count).flatMap fun j =>
    if hit f j c then [(⟨j,c⟩ : Occ)] else []) = _
  rw [Matrix.occurrences, List.filter_flatMap]
  congr 1
  funext j
  change _ = List.filter (fun o : Occ => o.col == c)
    (((List.range (4 * f.rounds)).filter (hit f j)).map (fun k => ⟨j,k⟩))
  rw [List.filter_map]
  have heq : ((fun o : Occ => o.col == c) ∘ fun k => ⟨j,k⟩) =
      (fun k => decide (k = c)) := by funext k; apply Bool.eq_iff_iff.mpr; simp
  have nd : ((List.range (4 * f.rounds)).filter (hit f j)).Nodup :=
    (List.pairwise_lt_range.filter (hit f j)).imp (fun h => Nat.ne_of_lt h)
  rw [heq, List.filter_eq, nd.count]
  cases h : hit f j c <;> simp [hc, h]

end Lax512824Proofs.GeoRoles.PrinterProof
