import Lax512824Proofs.GeoRoles.PrintBranchRoles
import Lax512824Proofs.GeoRoles.PrintSelectOrder
import Lax512824Proofs.GeoRoles.WinBaseFork

/-! On each side of a fork, the first square is the spare or the marker
of the least selected row. An odd variable puts a lead before that square. -/
namespace Lax512824Proofs.GeoRoles.PrinterProof
open Lax512824Proofs.GeoRoles.DrawingReview Lax512824Proofs.GeoRoles.Printer Lax512824Proofs.GeoRoles.WinnerReview

theorem rows_increase (f : Matrix) (c : Nat) :
    (rows f false c).Pairwise (fun o t => o.row < t.row) := by
  rw [rows_eq]
  exact List.pairwise_map.mpr (List.Pairwise.filter _ List.pairwise_lt_range)

theorem rows_test (f : Matrix) (c : Nat) (p : Nat → Bool) :
    (List.range f.count).any (fun j => p j && hit f j c) = false ↔
      ∀ u ∈ rows f false c, p u.row = false := by
  simp [rows_eq]
  grind

private theorem marker_first {f : Matrix} {v : Nat} {o : Occ}
    (hv : v ∈ f.variables) (p : Bool) (ho : o ∈ f.occurrences) :
    firstSquare f v p (.marker o) = true ↔
      ∃ ys, rows f false (column v p) = o :: ys := by
  have hc := column_eq f _ (side_bound hv p)
  simp only [firstSquare, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨he,h⟩
    have hm : o ∈ rows f false (column v p) := by rw [hc]; simp [ho, he]
    apply (head_iff_first (k := Occ.row) (rows_increase f _) hm).mpr
    rw [he]
    simpa using (rows_test f o.col (fun j => decide (j < o.row))).mp h
  · intro h
    have hm : o ∈ rows f false (column v p) := by obtain ⟨_,h⟩ := h; rw [h]; simp
    have he : column v p = o.col := by
      rw [hc] at hm
      exact (eq_of_beq (List.mem_filter.mp hm).2).symm
    refine ⟨he, ?_⟩
    have hh := (head_iff_first (k := Occ.row) (rows_increase f _) hm).mp h
    rw [he] at hh
    apply (rows_test f o.col (fun j => decide (j < o.row))).mpr
    simpa using hh

private theorem first_square {f : Matrix} {v : Nat} {y : Base}
    (hv : v ∈ f.variables) (p : Bool) (hy : y ∈ f.order) :
    firstSquare f v p y = true ↔
      (squares v p (rows f false (column v p)) ++ [Base.merge v]).head? = some y := by
  cases y with
  | marker o =>
    rw [marker_first hv p (branch_info hy)]
    cases rows f false (column v p) <;> simp [squares, separated]
  | spare u q =>
    obtain ⟨_,hem⟩ : u ∈ f.variables ∧ rows f false (column u q) = [] := branch_info hy
    constructor
    · simp only [firstSquare, Bool.and_eq_true, beq_iff_eq]
      rintro ⟨rfl,rfl⟩
      rw [hem]
      rfl
    · cases rows f false (column v p) <;> simp [squares, separated, firstSquare]
  | _ => cases rows f false (column v p) <;> simp [squares, separated, firstSquare]

theorem branch_fork {f : Matrix} {v : Nat} {y : Base}
    (hv : v ∈ f.variables) (hy : y ∈ f.order) :
    baseEdge f (.fork v) y = true ↔ (Base.fork v,y) ∈ f.baseEdges := by
  have hx : (Base.fork v,y) ∈ f.baseEdges ↔
      ∃ p, (f.branch v p ++ [Base.merge v]).head? = some y := by
    simpa [br, eq_comm] using ((ordinary f (x := .fork v) (by simp) (br y)).symm.trans
      (fork_out f hv (br y)))
  rw [hx]
  by_cases h : v % 2 = 1
  · simp only [branch_rows hv, h]
    cases y <;> simp [baseEdge, firstSquare, h]
  · have hz : v % 2 = 0 := by omega
    simp only [branch_rows hv, hz, Bool.exists_bool,
      Nat.reduceBEq, Bool.false_eq_true, if_false, List.nil_append]
    rw [← first_square hv false hy, ← first_square hv true hy]
    cases y with
    | lead u q =>
      have hu : u % 2 = 1 := (show u ∈ f.variables ∧ u % 2 = 1 from branch_info hy).2
      have hn : v ≠ u := by omega
      simp [baseEdge, firstSquare, hn]
    | _ => simp [baseEdge, hz, or_comm]

theorem branch_lead {f : Matrix} {v : Nat} {y : Base} (p : Bool)
    (hv : v ∈ f.variables) (hp : v % 2 = 1) (hy : y ∈ f.order) :
    baseEdge f (.lead v p) y = true ↔ (Base.lead v p,y) ∈ f.baseEdges := by
  rw [baseEdge, first_square hv p hy]
  let xs := squares v p (rows f false (column v p)) ++ [Base.merge v]
  obtain ⟨a,as,ha⟩ : ∃ a as, xs = a :: as := by
    unfold xs
    cases squares v p (rows f false (column v p)) <;> exact ⟨_,_,rfl⟩
  have hb : (Base.lead v p,a) ∈ f.baseEdges := by
    apply side_step hv p
    rw [branch_rows hv p]
    simp only [hp, beq_self_eq_true, if_true, List.cons_append, List.nil_append]
    change _ ∈ steps (.fork v :: .lead v p :: xs)
    rw [ha]
    exact .tail _ (.head _)
  change xs.head? = some y ↔ _
  rw [ha]
  simp only [List.head?_cons, Option.some.injEq]
  exact ⟨fun h => h ▸ hb, fun h => base_unique f (by simp) (by simp) hb h⟩

end Lax512824Proofs.GeoRoles.PrinterProof
