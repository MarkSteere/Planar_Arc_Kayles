import Lax512824Proofs.GeoRoles.PrintSelectPick

/-! Directed adjacency on the clause and literal selectors. Both endpoints
have already been enumerated, including the possible terminal clause zero. -/
namespace Lax512824Proofs.GeoRoles.PrinterProof
open Lax512824Proofs.GeoRoles.Printer Lax512824Proofs.GeoRoles.WinnerReview

private theorem first_col_iff (f : Matrix) (o : Occ) (ho : o ∈ f.row o.row) :
    earlierCol f o = false ↔ ∃ ts, f.row o.row = o :: ts := by
  rw [head_iff_first (k := Occ.col) (increasing_row f o.row) ho]
  simp only [earlierCol, ← Bool.not_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h u hu he
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hu
    obtain ⟨hm,hb⟩ := List.mem_filter.mp hc
    exact h ⟨c,hm,he,hb⟩
  · rintro h ⟨c,hc,he,hb⟩
    exact h ⟨o.row,c⟩ (List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,hb⟩,rfl⟩) he

private theorem select_clause {f : Matrix} (j : Nat) {y : Base}
    (hy : SelectorInfo f y) :
    baseEdge f (.clause j) y = true ↔ (Base.clause j,y) ∈ f.baseEdges := by
  constructor
  · intro h
    cases y <;> simp [baseEdge] at h
    case skipClause k =>
      subst j
      exact hy.1
    case pick o =>
      obtain ⟨rfl,hfirst⟩ := h
      obtain ⟨hj,hm⟩ := hy
      have hc : f.count ≠ 0 := by omega
      obtain ⟨ts,he⟩ := (first_col_iff f o hm).mp hfirst
      apply row_edge hj
      simp [Matrix.choices, hc, he, separated, steps]
    case empty k =>
      subst j
      exact hy
  · intro h
    rcases row_clause_src h with ⟨bs,he⟩ | ⟨_,rfl⟩
    · by_cases hc : f.count = 0
      · simp [Matrix.choices,hc] at he
      cases hr : f.row j with
      | nil =>
        simp [Matrix.choices,hc,hr] at he
        rw [← he.1]
        simp [baseEdge]
      | cons o ts =>
        simp [Matrix.choices,hc,hr,separated] at he
        rw [← he.1]
        have hm : o ∈ f.row j := by simp [hr]
        have hj := occurrence_row_eq hm
        subst j
        simp [baseEdge,(first_col_iff f o hm).mpr ⟨ts,hr⟩]
    · simp [baseEdge]

private theorem forced_base {f : Matrix} {x y z : Base} (h : (x,z) ∈ f.baseEdges)
    (nf : ∀ v, x ≠ .fork v) (nc : ∀ j, x ≠ .clause j) :
    (x,y) ∈ f.baseEdges ↔ y = z :=
  ⟨fun hy => base_unique f nf nc hy h, fun e => e.symm ▸ h⟩

theorem selector_edge (f : Matrix) (x y : Base) (hx : x ∈ f.order) (hy : y ∈ f.order)
    (hv : variableBase x = false) :
    Printer.baseEdge f x y = true ↔ (x,y) ∈ f.baseEdges := by
  have hs := selector_info hx
  have ht := selector_info hy
  cases x <;> try contradiction
  case clause j => exact select_clause j ht
  case skipClause j =>
    rw [forced_base hs.2 (by simp) (by simp)]
    cases y <;> simp [baseEdge]
    exact eq_comm
  case pick o => exact select_pick hs ht
  case skipLiteral t =>
    rw [forced_base hs.2 (by simp) (by simp)]
    cases y <;> simp [baseEdge]
    exact eq_comm
  case empty j =>
    cases y <;> simp [baseEdge, row_empty_src]

end Lax512824Proofs.GeoRoles.PrinterProof
