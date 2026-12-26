import Lax512824Proofs.GeoRoles.PrintRank
import Lax512824Proofs.GeoRoles.PrintScan

/-!
A leg visits its crossings in two blocks. On a horizontal leg the
positive block is in row order and the negative block in reverse column
order. On a vertical leg they are in column and row order respectively.
Going backward reverses the entire list.
-/
namespace Lax512824Proofs.GeoRoles.PrinterProof
open Lax512824Proofs.GeoRoles.Printer

private theorem column_order (f : Matrix) :
    (byColumn f false).Pairwise (fun t u => colFirst t u = true) := by
  change ((List.range (4 * f.rounds)).flatMap (rows f false)).Pairwise _
  refine List.pairwise_flatMap.mpr ⟨?_, List.pairwise_lt_range.imp ?_⟩
  · intro c _
    rw [rows_eq]
    apply List.pairwise_map.mpr
    exact (List.pairwise_lt_range.filter _).imp (fun h =>
      decide_eq_true (Or.inr ⟨rfl, h⟩))
  · intro c d cd t ht u hu
    rw [rows_eq] at ht hu
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
    exact decide_eq_true (Or.inl cd)

private theorem column_mem (f : Matrix) (t : Occ) :
    t ∈ byColumn f false ↔ t ∈ f.occurrences := by
  change t ∈ (List.range (4 * f.rounds)).flatMap (rows f false) ↔ _
  constructor
  · intro h
    obtain ⟨c, hc, ht⟩ := List.mem_flatMap.mp h
    rw [column_eq f c (List.mem_range.mp hc)] at ht
    exact (List.mem_filter.mp ht).1
  · intro h
    have hc : t.col < 4 * f.rounds := by
      obtain ⟨_, _, he⟩ := List.mem_flatMap.mp h
      obtain ⟨_, hx, rfl⟩ := List.mem_map.mp he
      exact List.mem_range.mp (List.mem_filter.mp hx).1
    refine List.mem_flatMap.mpr ⟨t.col, List.mem_range.mpr hc, ?_⟩
    rw [column_eq f t.col hc]
    exact List.mem_filter.mpr ⟨h, by simp⟩

private theorem select_eq (xs : List Occ) (p : Occ → Bool) :
    (xs.flatMap fun t => if p t then [t] else []) = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons t ts ih => cases h : p t <;> simp [h, ih]

private def ascending (f : Matrix) (o : Occ) (h : Bool) : List Occ :=
  let meets := fun t => if h then crossing t o else crossing o t
  let odds := if h then f.occurrences else byColumn f false
  let evens := if h then (byColumn f false).reverse else f.occurrences
  odds.filter (fun t => positive t && meets t) ++
    evens.filter (fun t => !positive t && meets t)

private theorem visitors_eq (f : Matrix) (o : Occ) (h : Bool) :
    visitors f o h =
      if forward o then ascending f o h else (ascending f o h).reverse := by
  cases h <;> cases hf : forward o <;>
    simp only [visitors, ascending, hf, occ_eq, occ_rev, by_col_rev, select_eq,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.filter_reverse, List.reverse_append, List.reverse_reverse]

theorem visitors_iff (f : Matrix) (o : Occ) (h : Bool) (t : Occ) :
    t ∈ visitors f o h ↔ t ∈ f.occurrences ∧
      (if h then crossing t o else crossing o t) = true := by
  rw [visitors_eq]
  have hm : t ∈ ascending f o h ↔ t ∈ f.occurrences ∧
      (if h then crossing t o else crossing o t) = true := by
    cases h <;> cases hp : positive t <;> simp [ascending, hp, column_mem]
  split
  · exact hm
  · exact List.mem_reverse.trans hm

theorem visitors_mem (f : Matrix) (o : Occ) (h : Bool) {t : Occ}
    (ht : t ∈ visitors f o h) : t ∈ f.occurrences :=
  ((visitors_iff f o h t).mp ht).1

private theorem asc_order (f : Matrix) (o : Occ) (h : Bool) :
    (ascending f o h).Pairwise (fun t u =>
      before ((if h then high else low) t) ((if h then high else low) u) = true) := by
  unfold ascending
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · have hs : (if h then f.occurrences else byColumn f false).Pairwise
        (fun t u => (if h then rowFirst else colFirst) t u = true) := by
      cases h
      · exact column_order f
      · exact row_pairs f
    apply List.Pairwise.imp_of_mem _ (hs.filter _)
    intro t u ht hu htu
    have pt := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp ht).2).1
    have pu := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hu).2).1
    cases h <;> simpa [before, low, high, pt, pu, markerFirst] using htu
  · have hs : (if h then (byColumn f false).reverse else f.occurrences).Pairwise
        (fun t u => (if h then colFirst u t else rowFirst t u) = true) := by
      cases h
      · exact row_pairs f
      · exact List.pairwise_reverse.mpr (column_order f)
    apply List.Pairwise.imp_of_mem _ (hs.filter _)
    intro t u ht hu htu
    have pt : positive t = false := by
      simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp ht).2).1
    have pu : positive u = false := by
      simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hu).2).1
    cases h <;> simpa [before, low, high, pt, pu, markerFirst] using htu
  · intro t ht u hu
    have pt := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp ht).2).1
    have pu : positive u = false := by
      simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hu).2).1
    cases h <;> simp [before, low, high, pt, pu]

theorem visitors_sorted (f : Matrix) (o : Occ) (_ho : o ∈ f.occurrences) (h : Bool) :
    (visitors f o h).Pairwise (fun t u => ahead o h t u = true) := by
  rw [visitors_eq]
  cases hf : forward o <;>
    simpa [ahead, hf, List.pairwise_reverse] using asc_order f o h

end Lax512824Proofs.GeoRoles.PrinterProof
