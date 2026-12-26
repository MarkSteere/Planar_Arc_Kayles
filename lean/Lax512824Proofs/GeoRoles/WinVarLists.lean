import Lax512824Proofs.GeoRoles.WinTools

/-!
One assignment selects exactly one branch of each ring. All selected vertices
occur in the base order, although a negative branch is read in reverse there.
Counting occurrences avoids any assumption that play follows the rank order.
-/

namespace Lax512824Proofs.GeoRoles.WinnerReview
open Lax512824Proofs.GeoRoles.DrawingReview

private theorem simple_of_count {xs : List Base} (h : ∀ x, xs.count x ≤ 1) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.count_cons] at h
    refine List.nodup_cons.mpr ⟨?_, ih fun y => ?_⟩
    · specialize h x
      simp at h
      exact fun hx => (Nat.ne_of_gt (List.count_pos_iff.mpr hx)) h
    · specialize h y
      omega

private theorem assigned_simple (f : Matrix) (a : Nat → Bool) :
    (assigned f a ++ [Base.clause 0]).Nodup := by
  apply simple_of_count
  intro x
  let side (v : Nat) (b : Bool) :=
    [Base.fork v] ++ f.branch v b ++ [.merge v] ++ bridgeList v
  have hpath (vs : List Nat) :
      (vs.flatMap fun v => side v (a v)).count x ≤
      (vs.flatMap fun v => side v true).count x +
      (vs.flatMap fun v => f.branch v false).count x := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.flatMap_cons, List.count_append]
      cases a v <;> simp only [side, List.count_append] at ih ⊢ <;> omega
  have hc : [Base.clause 0].count x ≤ (f.selectors.flatMap f.block).count x := by
    by_cases h : Base.clause 0 = x
    · subst x
      have hm : Base.clause 0 ∈ f.selectors.flatMap f.block :=
        List.mem_flatMap.mpr ⟨0, by simp [Matrix.selectors]; omega, by simp [Matrix.block]⟩
      simpa using List.count_pos_iff.mpr hm
    · simp [h]
  have h := count_once f.order_nodup x
  specialize hpath f.variables
  simp only [Matrix.order, assigned, List.count_append, List.count_reverse, side] at h hpath ⊢
  omega

/-- The history through a station is a prefix of the selected play through clause zero. -/
theorem station_simple (f : Matrix) (a : Nat → Bool) (v : Nat) (hv : v ≤ 2 * f.rounds) :
    (chosen f a v ++ [station f v]).Nodup := by
  have h := assigned_simple f a
  rcases Nat.eq_or_lt_of_le hv with rfl | lt
  · rw [station, if_neg (Nat.lt_irrefl _)]
    exact h
  have e : f.variables =
      List.range v ++ [v] ++ (List.range (2 * f.rounds - (v+1))).map (fun n => v+1+n) := by
    rw [← List.range_succ, ← List.range_add, Nat.add_sub_of_le lt]
    rfl
  rw [station, if_pos lt]
  unfold assigned at h
  rw [e, List.flatMap_append, List.flatMap_append] at h
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc] at h
  -- Remove clause zero, the later rings, the bridge, the merge and the branch.
  iterate 5 replace h := (List.nodup_append.mp h).1
  exact h

/-- Updating the current variable leaves the played prefix unchanged. -/
theorem chosen_step (f : Matrix) (a : Nat → Bool) (v : Nat) (b : Bool) :
    chosen f (fun i => if i = v then b else a i) (v+1) =
      (chosen f a v ++ [.fork v]) ++ (f.branch v b ++ [.merge v] ++ bridgeList v) := by
  unfold chosen
  rw [List.range_succ, List.flatMap_append]
  have he : (List.range v).flatMap (fun u =>
      [Base.fork u] ++ f.branch u (if u = v then b else a u) ++ [.merge u] ++ bridgeList u) =
      chosen f a v := by
    unfold chosen
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    rw [if_neg (Nat.ne_of_lt (List.mem_range.mp hi))]
  rw [he]
  simp [List.append_assoc, chosen]

private theorem steps_join (xs : List Base) (x : Base) (ys : List Base) :
    steps (xs ++ [x] ++ ys) = steps (xs ++ [x]) ++ steps (x :: ys) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs =>
      change (a,b) :: steps (b :: bs ++ [x] ++ ys) =
        (a,b) :: (steps (b :: bs ++ [x]) ++ steps (x :: ys))
      rw [ih]

/-- Concatenate the chosen side with the path out of its merge. -/
theorem ring_steps (f : Matrix) {v : Nat} (hv : v ∈ f.variables) (b : Bool) :
    ∀ e ∈ steps (.fork v :: ((f.branch v b ++ [.merge v] ++ bridgeList v) ++
      [station f (v+1)])), e ∈ f.baseEdges := by
  intro e he
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨v, hv, ?_⟩
  have heq := steps_join ([Base.fork v] ++ f.branch v b) (.merge v)
    (bridgeList v ++ [f.following v])
  rw [List.append_assoc _ _ (bridgeList v ++ [f.following v])] at heq
  change e ∈ steps (.fork v :: ((f.branch v b ++ [.merge v] ++ bridgeList v) ++
    [f.following v])) at he
  simp only [List.append_assoc, List.cons_append, List.nil_append] at heq he
  rw [heq] at he
  rcases List.mem_append.mp he with h | h
  · apply List.mem_append_left
    cases b
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

theorem ring_internal (f : Matrix) (v : Nat) (b : Bool)
    {x : Base} (hx : x ∈ f.branch v b ++ [.merge v] ++ bridgeList v) :
    (∀ i, x ≠ .fork i) ∧ (∀ j, x ≠ .clause j) ∧ (∀ o, x ≠ .pick o) := by
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with (h | rfl) | h
  · unfold Matrix.branch at h
    rcases List.mem_append.mp h with h | h
    · split at h <;> simp at h
      subst x
      simp
    · split at h
      · obtain rfl := List.mem_singleton.mp h
        simp
      · unfold separated at h
        split at h <;> simp at h
        rcases h with rfl | ⟨_,_,rfl | rfl⟩ <;> simp
  · simp
  · unfold bridgeList at h
    split at h <;> simp at h
    subst x
    simp

end Lax512824Proofs.GeoRoles.WinnerReview
