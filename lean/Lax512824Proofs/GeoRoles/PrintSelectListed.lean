import Lax512824Proofs.GeoRoles.PrintSpec
import Lax512824Proofs.GeoRoles.WinBaseRow

/-! A listed skip has a forced exit. A listed empty-row vertex and a
listed skip to another clause each certify the edge from their clause. -/
namespace Lax512824Proofs.GeoRoles.PrinterProof
open Lax512824Proofs.GeoRoles.WinnerReview

def SelectorInfo (f : Matrix) : Base → Prop
  | .pick o => o.row < f.count ∧ o ∈ f.row o.row
  | .skipLiteral t => t ∈ f.row t.row ∧ (.skipLiteral t, .pick t) ∈ f.baseEdges
  | .empty j => (.clause j, .empty j) ∈ f.baseEdges
  | .skipClause j => (.clause j, .skipClause j) ∈ f.baseEdges ∧
      (.skipClause j, .clause (j+1)) ∈ f.baseEdges
  | .badStart | .badEnd => False
  | _ => True

theorem row_edge {f : Matrix} {j : Nat} {x y : Base} (hj : j < f.count)
    (h : (x,y) ∈ steps (.clause j :: f.choices j)) : (x,y) ∈ f.baseEdges :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨j,List.mem_range.mpr (by omega),List.mem_append_left _ h⟩)

private theorem selector_branch {f : Matrix} {x : Base} {v : Nat} {s : Bool}
    (h : x ∈ f.branch v s) : SelectorInfo f x := by
  simp [Matrix.branch] at h
  rcases h with ⟨_,rfl⟩ | h
  · trivial
  split at h
  · obtain rfl := List.mem_singleton.mp h
    trivial
  generalize List.filter _ _ = os at h
  cases os with
  | nil => cases h
  | cons a ts =>
    simp [separated] at h
    rcases h with rfl | ⟨_,_,rfl | rfl⟩ <;> trivial

private theorem selector_choice {f : Matrix} {x : Base} {j : Nat}
    (hj : j < max 1 f.count) (h : x ∈ f.choices j) : SelectorInfo f x := by
  by_cases hc : f.count = 0
  · simp [Matrix.choices, hc] at h
  have hj' : j < f.count := by omega
  cases he : f.row j with
  | nil =>
    have eq : f.choices j = [.empty j] := by simp [Matrix.choices, hc, he]
    rw [eq] at h
    obtain rfl := List.mem_singleton.mp h
    exact row_edge hj' (by rw [eq]; exact List.mem_cons_self)
  | cons a ts =>
    have eq : f.choices j = Base.pick a :: ts.flatMap fun t =>
        [.skipLiteral t, .pick t] := by simp [Matrix.choices, hc, he, separated]
    have pick (o : Occ) (ho : o ∈ f.row j) : SelectorInfo f (.pick o) := by
      simp only [SelectorInfo, occurrence_row_eq ho]
      exact ⟨hj', ho⟩
    rw [eq] at h
    simp at h
    rcases h with rfl | ⟨o,ho,rfl | rfl⟩
    · exact pick _ (by simp [he])
    · have hm : o ∈ f.row j := by simp [he,ho]
      refine ⟨by rw [occurrence_row_eq hm]; exact hm, row_edge hj' ?_⟩
      obtain ⟨p,s,rfl⟩ := List.append_of_mem ho
      rw [eq, List.flatMap_append]
      exact row_step (p := Base.clause j :: Base.pick a ::
        p.flatMap fun t => [Base.skipLiteral t, .pick t])
    · exact pick _ (by simp [he,ho])

theorem selector_info {f : Matrix} {x : Base} (hx : x ∈ f.order) : SelectorInfo f x := by
  simp only [Matrix.order, List.mem_append, List.mem_reverse, List.mem_flatMap] at hx
  rcases hx with (⟨v,_,h⟩ | ⟨j,hj,h⟩) | ⟨v,_,h⟩
  · simp [bridgeList, or_assoc] at h
    rcases h with rfl | h | rfl | ⟨_,rfl⟩
    · trivial
    · exact selector_branch h
    · trivial
    · trivial
  · simp [Matrix.block] at h
    rcases h with rfl | h | ⟨hnext,rfl⟩
    · trivial
    · exact selector_choice (List.mem_range.mp hj) h
    · have emit (x y : Base) (h : (x,y) ∈ steps
          [Base.clause j, .skipClause j, .clause (j+1)]) : (x,y) ∈ f.baseEdges := by
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨j, hj, List.mem_append_right _ ?_⟩
        rw [if_pos hnext]
        exact h
      exact ⟨emit _ _ List.mem_cons_self,
        emit _ _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · exact selector_branch h

end Lax512824Proofs.GeoRoles.PrinterProof
