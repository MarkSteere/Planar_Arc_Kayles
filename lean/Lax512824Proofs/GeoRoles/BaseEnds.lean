import Lax512824Proofs.GeoRoles.Graph

/-!
Endpoint coverage of the base graph. The second branch of each variable is
read backwards in the rank order, which preserves membership. Each occurrence
also has a pick and a marker in the base order for the two ends of its return.
-/

namespace Lax512824Proofs.GeoRoles

theorem steps_mem {α : Type} {xs : List α} {e : α × α} (he : e ∈ steps xs) :
    e.1 ∈ xs ∧ e.2 ∈ xs := by
  obtain ⟨ha, hb⟩ := List.of_mem_zip he
  exact ⟨ha, List.mem_of_mem_tail hb⟩

private theorem step_ends {xs ys : List Base} {e : Base × Base}
    (he : e ∈ steps xs) (h : ∀ b ∈ xs, b ∈ ys) :
    e.1 ∈ ys ∧ e.2 ∈ ys :=
  ⟨h _ (steps_mem he).1, h _ (steps_mem he).2⟩

private theorem square_mem (sq delay : Occ → Base) {xs : List Occ} {o : Occ}
    (ho : o ∈ xs) : sq o ∈ separated sq delay xs := by
  cases xs with
  | nil => simp at ho
  | cons a rest =>
    apply List.mem_cons.mpr
    rcases List.mem_cons.mp ho with rfl | h
    · exact .inl rfl
    · exact .inr (List.mem_flatMap.mpr ⟨o, h, by simp⟩)

namespace Matrix

private theorem front_mem (f : Matrix) {v : Nat} (hv : v ∈ f.variables)
    {b : Base} (hb : b ∈ [Base.fork v] ++ f.branch v true ++ [.merge v] ++ bridgeList v) :
    b ∈ f.order :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, hb⟩))

private theorem branch_mem (f : Matrix) {v : Nat} (hv : v ∈ f.variables)
    {s : Bool} {b : Base} (hb : b ∈ f.branch v s) : b ∈ f.order := by
  cases s with
  | true => exact f.front_mem hv (by simp [hb])
  | false =>
    exact List.mem_append_right _ (List.mem_reverse.mpr (List.mem_flatMap.mpr ⟨v, hv, hb⟩))

private theorem block_mem (f : Matrix) {j : Nat} (hj : j ∈ f.selectors)
    {b : Base} (hb : b ∈ f.block j) : b ∈ f.order :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, hj, hb⟩))

private theorem following_mem (f : Matrix) (v : Nat) : f.following v ∈ f.order := by
  unfold following
  split
  · exact f.front_mem (v := v+1) (by simpa [variables]) (by simp)
  · exact f.block_mem (j := 0) (by simp [selectors]; omega) (by simp [block])

private theorem ring_ends (f : Matrix) {v : Nat} (hv : v ∈ f.variables)
    {e : Base × Base} (he : e ∈ f.ringEdges v) : e.1 ∈ f.order ∧ e.2 ∈ f.order := by
  have side (s : Bool) (h : e ∈ steps ([Base.fork v] ++ f.branch v s ++ [.merge v])) :
      e.1 ∈ f.order ∧ e.2 ∈ f.order := by
    apply step_ends h
    intro b hb
    simp only [List.mem_append, List.mem_singleton, or_assoc] at hb
    rcases hb with rfl | hbranch | rfl
    · exact f.front_mem hv (by simp)
    · exact f.branch_mem hv hbranch
    · exact f.front_mem hv (by simp)
  simp only [ringEdges, List.mem_append, or_assoc] at he
  rcases he with ht | hf | hnext
  · exact side true ht
  · exact side false hf
  · apply step_ends hnext
    intro b hb
    simp only [List.mem_append, List.mem_singleton, or_assoc] at hb
    rcases hb with rfl | hbridge | rfl
    · exact f.front_mem hv (by simp)
    · exact f.front_mem hv (by simp [hbridge])
    · exact f.following_mem v

private theorem clause_ends (f : Matrix) {j : Nat} (hj : j ∈ f.selectors)
    {e : Base × Base} (he : e ∈ f.clauseEdges j) : e.1 ∈ f.order ∧ e.2 ∈ f.order := by
  rcases List.mem_append.mp he with h | h
  · apply step_ends h
    intro b hb
    exact f.block_mem hj (List.mem_append_left _ hb)
  · split at h
    · rename_i hnext
      apply step_ends h
      intro b hb
      simp at hb
      rcases hb with rfl | rfl | rfl
      · exact f.block_mem hj (by simp [block])
      · exact f.block_mem hj (by simp [block, hnext])
      · exact f.block_mem (j := j+1) (by simp [selectors]; omega) (by simp [block])
    · simp at h

theorem base_ends (f : Matrix) {e : Base × Base} (he : e ∈ f.baseEdges) :
    e.1 ∈ f.order ∧ e.2 ∈ f.order := by
  rcases List.mem_append.mp he with h | h
  · obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp h
    exact f.ring_ends hv he
  · obtain ⟨j, hj, he⟩ := List.mem_flatMap.mp h
    exact f.clause_ends hj he

theorem pick_mem (f : Matrix) {o : Occ} (ho : o ∈ f.occurrences) :
    Base.pick o ∈ f.order := by
  obtain ⟨j, hj, hrow⟩ := List.mem_flatMap.mp ho
  have hj' := List.mem_range.mp hj
  apply f.block_mem (j := j) (by simp [selectors]; omega)
  have hc : f.count ≠ 0 := by omega
  have hp := square_mem Base.pick Base.skipLiteral hrow
  simp [block, choices, hc, List.ne_nil_of_mem hrow, hp]

theorem marker_mem (f : Matrix) {o : Occ} (ho : o ∈ f.occurrences) :
    Base.marker o ∈ f.order := by
  have hcol : o.col < 4 * f.rounds := by
    obtain ⟨j, _, hrow⟩ := List.mem_flatMap.mp ho
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hrow
    exact List.mem_range.mp (List.mem_filter.mp hc).1
  let v := o.col / 2
  let s := decide (o.col % 2 = 1)
  have hv : v ∈ f.variables := by simp [v, variables]; omega
  have hc : o.col = 2 * v + s.toNat := by
    unfold v s
    by_cases ha : o.col % 2 = 1 <;> simp [ha] <;> omega
  have hit : o ∈ f.occurrences.filter (fun p => p.col == 2 * v + s.toNat) :=
    List.mem_filter.mpr ⟨ho, beq_iff_eq.mpr hc⟩
  apply f.branch_mem hv (s := s)
  have hm := square_mem Base.marker Base.between hit
  simp [branch, List.ne_nil_of_mem hit, hm]

end Matrix
end Lax512824Proofs.GeoRoles
