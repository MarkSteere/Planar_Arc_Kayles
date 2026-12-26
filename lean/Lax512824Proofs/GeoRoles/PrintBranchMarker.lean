import Lax512824Proofs.GeoRoles.PrintBranchHead

/-! The successor of a marker is either the delay at the next hit of its
column, or the merge if no later row is selected. -/
namespace Lax512824Proofs.GeoRoles.PrinterProof
open Lax512824Proofs.GeoRoles.Printer Lax512824Proofs.GeoRoles.WinnerReview

private theorem column_index {f : Matrix} {o : Occ} (ho : o ∈ f.occurrences) :
    o.col / 2 ∈ f.variables ∧ column (o.col / 2) (o.col % 2 == 1) = o.col := by
  obtain ⟨_, _, hrow⟩ := List.mem_flatMap.mp ho
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hrow
  have h := List.mem_range.mp (List.mem_filter.mp hc).1
  simp [Matrix.variables, column]
  split <;> omega

private theorem column_membership {f : Matrix} {o t : Occ}
    (ho : o ∈ f.occurrences) (ht : t ∈ f.occurrences) :
    t ∈ rows f false o.col ↔ o.col = t.col := by
  obtain ⟨hv,hc⟩ := column_index ho
  have h := side_bound hv (o.col % 2 == 1)
  rw [hc] at h
  rw [column_eq f _ h]
  simp only [List.mem_filter, ht, true_and, beq_iff_eq]
  exact eq_comm

private theorem marker_delay {f : Matrix} {o t : Occ}
    (ho : o ∈ f.occurrences) (ht : t ∈ f.occurrences) :
    baseEdge f (.marker o) (.between t) = true ↔ (o,t) ∈ steps (rows f false o.col) := by
  have hm := (column_membership ho ho).mpr rfl
  have he := column_membership ho ht
  simp only [baseEdge, Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff, noRowBetween,
    Bool.not_eq_true', rows_test _ _ (fun j => decide (o.row < j ∧ j < t.row))]
  constructor
  · rintro ⟨⟨hc,hl⟩,hn⟩
    rw [step_iff_between (k := Occ.row) (rows_increase _ _) hm (he.mpr hc)]
    exact ⟨hl,fun u hu => of_decide_eq_false (hn u hu)⟩
  · intro h
    have hm' : t ∈ rows f false o.col := (steps_mem h).2
    obtain ⟨hl,hn⟩ := (step_iff_between (k := Occ.row) (rows_increase _ _) hm hm').mp h
    exact ⟨⟨he.mp hm',hl⟩,fun u hu => decide_eq_false (hn u hu)⟩

private theorem marker_end {f : Matrix} {o : Occ} (ho : o ∈ f.occurrences) (v : Nat) :
    baseEdge f (.marker o) (.merge v) = true ↔
    v = o.col / 2 ∧ ∃ p, rows f false o.col = p ++ [o] := by
  have hm := (column_membership ho ho).mpr rfl
  have hs := rows_increase f o.col
  simp only [baseEdge, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    rows_test _ _ (fun j => decide (o.row < j))]
  apply and_congr
  · omega
  constructor
  · intro h
    obtain ⟨p,s,he⟩ := List.append_of_mem hm
    rw [he] at h hs
    cases s with
    | nil => exact ⟨p, he⟩
    | cons a s =>
      have ha := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 a (.head _)
      exact (of_decide_eq_false (h a (by simp)) ha).elim
  · rintro ⟨p,he⟩
    rw [he] at hs ⊢
    intro u hu
    apply decide_eq_false
    rcases List.mem_append.mp hu with hu | hu
    · exact Nat.lt_asymm ((List.pairwise_append.mp hs).2.2 u hu o (.head _))
    · obtain rfl := List.mem_singleton.mp hu
      exact Nat.lt_irrefl _

private def delays (s : List Occ) : List Base :=
  s.flatMap fun t => [Base.between t, Base.marker t]

private theorem marker_suffix {f : Matrix} {o : Occ} (ho : o ∈ f.occurrences)
    {p s : List Occ} (h : rows f false o.col = p ++ o :: s) :
    ∃ q, [Base.fork (o.col / 2)] ++ f.branch (o.col / 2) (o.col % 2 == 1) ++
        [Base.merge (o.col / 2)] =
      q ++ Base.marker o :: (delays s ++ [.merge (o.col / 2)]) := by
  obtain ⟨hv,hc⟩ := column_index ho
  rw [branch_rows hv, hc, h]
  let v := o.col / 2
  let start := [Base.fork v] ++ (if v % 2 == 1 then [Base.lead v (o.col % 2 == 1)] else [])
  cases p with
  | nil =>
    refine ⟨start, ?_⟩
    simp [start, v, squares, separated, delays, List.append_assoc]
  | cons a xs =>
    refine ⟨start ++ [Base.marker a] ++ delays xs ++ [.between o], ?_⟩
    simp [start, v, squares, separated, delays, List.append_assoc]

private theorem true_marker_arc {f : Matrix} {o : Occ} {y : Base} (ho : o ∈ f.occurrences)
    (hy : y ∈ f.order) (h : baseEdge f (.marker o) y = true) : (Base.marker o,y) ∈ f.baseEdges := by
  apply side_step (column_index ho).1 (o.col % 2 == 1)
  cases y with
  | between t =>
    have ht := (show t ∈ f.occurrences ∧ _ from branch_info hy).1
    obtain ⟨p,s,hp⟩ := step_iff_split.mp ((marker_delay ho ht).mp h)
    obtain ⟨q,hq⟩ := marker_suffix ho hp
    rw [hq]
    exact row_step
  | merge v =>
    obtain ⟨rfl,p,hp⟩ := (marker_end ho v).mp h
    obtain ⟨q,hq⟩ := marker_suffix ho hp
    rw [hq]
    exact row_step
  | _ => contradiction

theorem branch_marker {f : Matrix} {o : Occ} {y : Base}
    (ho : o ∈ f.occurrences) (hy : y ∈ f.order) :
    baseEdge f (.marker o) y = true ↔ (Base.marker o,y) ∈ f.baseEdges := by
  refine ⟨true_marker_arc ho hy,fun ha => ?_⟩
  obtain ⟨p,s,hp⟩ := List.append_of_mem ((column_membership ho ho).mpr rfl)
  obtain ⟨q,hq⟩ := marker_suffix ho hp
  have unique (z : Base) (h : (Base.marker o,z) ∈
      steps (q ++ Base.marker o :: (delays s ++ [.merge (o.col / 2)]))) : y = z := by
    rw [← hq] at h
    exact base_unique f (by simp) (by simp) ha (side_step (column_index ho).1 _ h)
  cases s with
  | nil =>
    rw [unique (.merge (o.col / 2)) row_step]
    exact (marker_end ho _).mpr ⟨rfl,p,hp⟩
  | cons t s =>
    rw [unique (.between t) row_step] at hy ⊢
    have ht := (show t ∈ f.occurrences ∧ _ from branch_info hy).1
    exact (marker_delay ho ht).mpr (step_iff_split.mpr ⟨p,s,hp⟩)

end Lax512824Proofs.GeoRoles.PrinterProof
