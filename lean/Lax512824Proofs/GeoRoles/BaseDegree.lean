import Lax512824Proofs.GeoRoles.Incidence
import Lax512824Proofs.GeoRoles.BaseUnique

/-!
The base order allows two incidences per listed vertex. The merge of
each ring needs one more, as does its successor. Skipping a clause adds
one at the next clause. These extra sites are all distinct, and none
is a pick or a marker, leaving room there for the return arc.
-/
namespace Lax512824Proofs.GeoRoles

private theorem add_first_step (b a d : Base) (xs : List Base) :
    incidence b (steps (a :: d :: xs)) =
      [a].count b + [d].count b + incidence b (steps (d :: xs)) := by
  rw [show steps (a :: d :: xs) = [(a,d)] ++ steps (d :: xs) from rfl,
    incidence_append]
  rfl

private theorem path_count (b a z : Base) (xs : List Base) :
    incidence b (steps ([a] ++ xs ++ [z])) =
      [a].count b + 2 * xs.count b + [z].count b := by
  induction xs generalizing a with
  | nil => simp [incidence, steps]
  | cons d xs ih =>
    specialize ih d
    simp only [List.cons_append, List.nil_append] at ih ⊢
    rw [add_first_step, ih]
    simp only [List.count_cons, List.count_nil]
    omega

private theorem selector_count (b a : Base) (xs : List Base) :
    incidence b (steps (a :: xs)) ≤ [a].count b + 2 * xs.count b := by
  induction xs generalizing a with
  | nil => simp [incidence, steps]
  | cons d xs ih =>
    specialize ih d
    rw [add_first_step]
    simp only [List.count_cons, List.count_nil] at ih ⊢
    omega

private def positiveSide (f : Matrix) (v : Nat) : List Base :=
  [.fork v] ++ f.branch v true ++ [.merge v] ++ bridgeList v

private def extraSites (f : Matrix) : List Base :=
  f.variables.flatMap (fun v => [.merge v, f.following v]) ++
  f.selectors.map (fun j => .clause (j + 1))

private theorem ring_count (f : Matrix) (b : Base) (v : Nat) :
    incidence b (f.ringEdges v) =
      2 * ((positiveSide f v).count b + (f.branch v false).count b) +
        [Base.merge v, f.following v].count b := by
  unfold Matrix.ringEdges positiveSide
  simp only [incidence_append, path_count, List.count_append, List.count_cons,
    List.count_nil]
  omega

private theorem clause_count (f : Matrix) (b : Base) (j : Nat) :
    incidence b (f.clauseEdges j) ≤
      2 * (f.block j).count b + [Base.clause (j+1)].count b := by
  have hc := selector_count b (.clause j) (f.choices j)
  unfold Matrix.clauseEdges Matrix.block
  rw [incidence_append]
  split
  · have hs := path_count b (.clause j) (.clause (j+1)) [.skipClause j]
    simp only [List.cons_append, List.nil_append] at hs
    rw [hs]
    simp only [List.count_append]
    omega
  · simp only [List.count_append, List.count_nil]
    have h : incidence b [] = 0 := rfl
    rw [h]
    omega

private theorem base_count (f : Matrix) (b : Base) :
    incidence b f.baseEdges ≤ 2 * f.order.count b + (extraSites f).count b := by
  have rings (vs : List Nat) :
      incidence b (vs.flatMap f.ringEdges) =
        2 * ((vs.flatMap (positiveSide f)).count b +
             (vs.flatMap (fun v => f.branch v false)).count b) +
        (vs.flatMap (fun v => [Base.merge v, f.following v])).count b := by
    induction vs with
    | nil => simp [incidence]
    | cons v vs ih =>
      simp only [List.flatMap_cons, incidence_append, ring_count, ih, List.count_append]
      omega
  have clauses (js : List Nat) :
      incidence b (js.flatMap f.clauseEdges) ≤
        2 * (js.flatMap f.block).count b +
        (js.map (fun j => Base.clause (j+1))).count b := by
    induction js with
    | nil => simp [incidence]
    | cons j js ih =>
      have h := clause_count f b j
      simp only [List.flatMap_cons, incidence_append, List.count_append,
        List.map_cons, List.count_cons, List.count_nil] at h ⊢
      omega
  unfold Matrix.baseEdges Matrix.order extraSites
  rw [incidence_append, rings]
  unfold positiveSide
  simp only [List.count_append, List.count_reverse]
  have h := clauses f.selectors
  omega

private theorem extra_unique (f : Matrix) : (extraSites f).Nodup := by
  refine nd_append ?_ (nd_map List.nodup_range ?_) ?_
  · refine nd_flat List.nodup_range (fun v _ => ?_) ?_
    · unfold Matrix.following
      split <;> simp
    · intro v hv u hu x hx hy
      have hv' : v < 2 * f.rounds := List.mem_range.mp hv
      have hu' : u < 2 * f.rounds := List.mem_range.mp hu
      unfold Matrix.following at hx hy
      split at hx <;> split at hy <;> simp at hx hy <;>
        rcases hx with rfl | rfl <;> simp at hy <;> omega
  · intro i j h
    exact Nat.succ.inj (Base.clause.inj h)
  · intro x hx hy
    obtain ⟨v, _, h⟩ := List.mem_flatMap.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    unfold Matrix.following at h
    split at h <;> simp at h

theorem base_degree (f : Matrix) (b : Base) : incidence b f.baseEdges ≤ 3 := by
  have h := base_count f b
  have h₁ := count_once f.order_nodup b
  have h₂ := count_once (extra_unique f) b
  omega

private theorem no_extra_degree (f : Matrix) (b : Base) (hb : b ∉ extraSites f) :
    incidence b f.baseEdges ≤ 2 := by
  have h := base_count f b
  rw [List.count_eq_zero_of_not_mem hb] at h
  have h₁ := count_once f.order_nodup b
  omega

theorem pick_degree (f : Matrix) (o : Occ) : incidence (.pick o) f.baseEdges ≤ 2 := by
  apply no_extra_degree
  simp [extraSites, Matrix.following]
  intro v _
  split <;> simp

theorem marker_degree (f : Matrix) (o : Occ) : incidence (.marker o) f.baseEdges ≤ 2 := by
  apply no_extra_degree
  simp [extraSites, Matrix.following]
  intro v _
  split <;> simp

end Lax512824Proofs.GeoRoles
