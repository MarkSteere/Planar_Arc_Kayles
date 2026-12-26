import Lax512824Proofs.GeoRoles.WinTools

/-! The selectors and literal choices are fresh after the variable rings.
Marks acquired during a skip may be listed in either order. -/
namespace Lax512824Proofs.GeoRoles.WinnerReview
open Lax512824Proofs.GeoRoles.DrawingReview

private def clauseRole : Base → Prop
  | .clause _ | .skipClause _ | .pick _ | .skipLiteral _ | .empty _ => True
  | _ => False

private theorem after_rings (f : Matrix) (a : Nat → Bool) {b : Base}
    (hb : clauseRole b) : b ∉ assigned f a := by
  intro h
  obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h
  simp [bridgeList, Matrix.branch] at hv
  rcases hv with rfl | ⟨_, rfl⟩ | hm | rfl | ⟨_, rfl⟩ <;> try exact hb
  split at hm
  · obtain rfl := List.mem_singleton.mp hm
    exact hb
  · generalize List.filter _ _ = hits at hm
    cases hits with
    | nil => simp [separated] at hm
    | cons o os =>
      simp [separated] at hm
      rcases hm with rfl | ⟨_, _, rfl | rfl⟩ <;> exact hb

theorem selector_fresh (f : Matrix) (a : Nat → Bool) (j : Nat) :
    br (.skipClause j) ∉ seenAtClause f a j ∧ br (.clause (j+1)) ∉ seenAtClause f a j := by
  have hs := after_rings f a (b := .skipClause j) trivial
  have hc := after_rings f a (b := .clause (j+1)) trivial
  simp [seenAtClause, br, hs, hc]

theorem literal_fresh (f : Matrix) (a : Nat → Bool) (j : Nat) {b : Base}
    (hb : b ∈ f.choices j) : br b ∉ seenAtClause f a j := by
  have hp : ∀ o, br (.pick o) ∉ seenAtClause f a j := by
    intro o
    simp [seenAtClause, br, after_rings f a (b := .pick o) trivial]
  have hs : ∀ o, br (.skipLiteral o) ∉ seenAtClause f a j := by
    intro o
    simp [seenAtClause, br, after_rings f a (b := .skipLiteral o) trivial]
  simp only [Matrix.choices] at hb
  split at hb
  · cases hb
  split at hb
  · obtain rfl := List.mem_singleton.mp hb
    simp [seenAtClause, br, after_rings f a (b := .empty j) trivial]
  cases hr : f.row j with
  | nil => simp [hr, separated] at hb
  | cons o os =>
    simp [hr, separated] at hb
    rcases hb with rfl | ⟨t, _, rfl | rfl⟩
    · exact hp o
    · exact hs t
    · exact hp t

theorem literal_nodup (f : Matrix) {j : Nat} (hj : j < f.count) :
    (f.choices j).Nodup := by
  have h := f.order_nodup
  unfold Matrix.order at h
  have hrows := (List.nodup_append.mp (List.nodup_append.mp h).1).2.1
  have hsel : j ∈ f.selectors := by simp [Matrix.selectors]; omega
  have hblock : (f.block j).Nodup := (List.pairwise_flatMap.mp hrows).1 j hsel
  exact (List.nodup_append.mp (List.nodup_append.mp hblock).1).2.1

theorem through_pick {f : Matrix} (a : Nat → Bool) {o : Occ} {j : Nat}
    (hj : j < f.count) (hr : o.row = j) {p s : List Base}
    (he : f.choices j = p ++ .pick o :: s) :
    seenAtPick f a o = seenAtClause f a j ++ (p ++ [Base.pick o]).map br := by
  have hn := literal_nodup f hj
  rw [he] at hn
  have hp : Base.pick o ∉ p := fun h => (List.nodup_append.mp hn).2.2 _ h _ (by simp) rfl
  have ht : (f.choices j).take ((f.choices j).idxOf (.pick o) + 1) = p ++ [Base.pick o] := by
    simp [he, List.idxOf_append, hp, List.take_append, List.take_of_length_le (Nat.le_succ p.length)]
  simp [seenAtPick, selected, hr, ht, seenAtClause]

theorem skip_clause_marks (f : Matrix) (a : Nat → Bool) (j : Nat) (r : Role) :
    r ∈ br (.clause (j+1)) :: br (.skipClause j) :: seenAtClause f a j ↔
    r ∈ seenAtClause f a (j+1) := by
  simp [seenAtClause, List.range_succ, or_assoc, or_comm, or_left_comm]

theorem row_step {p s : List Base} {x y : Base} :
    (x,y) ∈ steps (p ++ x :: y :: s) := by
  induction p with
  | nil => exact List.mem_cons_self
  | cons z p ih =>
    cases p <;> exact List.mem_cons_of_mem _ ih

theorem occurrence_row_eq {f : Matrix} {j : Nat} {o : Occ} (h : o ∈ f.row j) : o.row = j := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  rfl

theorem row_sub {f : Matrix} {j : Nat} {o : Occ}
    (hj : j < f.count) (ho : o ∈ f.row j) : o ∈ f.occurrences :=
  List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ho⟩

theorem increasing_row (f : Matrix) (j : Nat) :
    (f.row j).Pairwise (fun o t => o.col < t.col) :=
  List.pairwise_map.mpr (List.Pairwise.filter _ List.pairwise_lt_range)

end Lax512824Proofs.GeoRoles.WinnerReview
