import PAK.Data

/-!
# Shape and coloring checks for the 24 marked trees

Each edge has its larger endpoint at the child. The checks use the Lean
kernel on the rows themselves. No equality about Grundy values is assumed.
-/

namespace PAK.Data

def Row.marks (r : Row) : List ℕ := r.x :: r.ys.filterMap id

theorem Row.mem_marks (r : Row) (v : ℕ) : v ∈ r.marks ↔ r.mark v := by
  simp [Row.marks, Row.mark, List.mem_filterMap]

/-- Each occurrence as a parent gives one child. A nonroot vertex also has
one parent. Charge every marked vertex for a spoke, even if it is unused. -/
def Row.degreeWithSpoke (r : Row) (v : ℕ) : ℕ :=
  r.parent.count v + (if v = 0 then 0 else 1) + (if v ∈ r.marks then 1 else 0)

private def edgesOK (r : Row) : Bool :=
  (List.range r.parent.length).all fun k =>
    let u := r.parent[k]?.getD 0
    decide (u < k+1 ∧ r.color u ≠ r.color (k+1))

private def marksOK (r : Row) : Bool :=
  r.marks.all fun v => decide (v < r.n ∧ r.color v = r.color r.x)

private def degreesOK (r : Row) : Bool :=
  (List.range r.n).all fun v => decide (r.degreeWithSpoke v ≤ 4)

private abbrev Good (r : Row) (q : ℕ) : Prop :=
  edgesOK r = true ∧ marksOK r = true ∧ degreesOK r = true ∧
  r.n ≤ 43 ∧ r.colors.length = r.n ∧ r.marks.Nodup ∧
  r.marks.length = (if q < 4 then 4 else 1) ∧
  r.ys.length = (if q < 4 then 4 else 0) ∧
  (q < 4 → ∀ j : Fin 4, r.ys[j.val]? = some none ↔ j.val = q ^^^ 3)

variable {h q u v : ℕ}

set_option maxHeartbeats 1600000 in
private theorem checked (hh : h = 4 ∨ h = 8) (hq : q < 16 ∧ q / 4 ≠ h / 4) :
    Good (row h q) q := by
  have ok : ∀ k : Fin 16, k.val / 4 ≠ h / 4 → Good (row h k.val) k.val := by
    rcases hh with rfl | rfl <;> decide +kernel
  exact ok ⟨q,hq.1⟩ hq.2

theorem edge_spec (hh : h = 4 ∨ h = 8) (hq : q < 16 ∧ q / 4 ≠ h / 4)
    (he : (row h q).link u v) :
    u < v ∧ v < (row h q).n ∧ (row h q).color u ≠ (row h q).color v := by
  obtain ⟨hv,hu⟩ := he
  obtain ⟨hk,_⟩ := List.getElem?_eq_some_iff.mp hu
  have f := List.all_eq_true.mp (checked hh hq).1 (v-1) (List.mem_range.mpr hk)
  simp only [hu, Option.getD_some, Nat.sub_add_cancel hv, decide_eq_true_eq] at f
  exact ⟨f.1, by unfold Row.n; omega, f.2⟩

theorem edge_color (hh : h = 4 ∨ h = 8) (hq : q < 16 ∧ q / 4 ≠ h / 4)
    (he : (row h q).link u v) : (row h q).color u ≠ (row h q).color v :=
  (edge_spec hh hq he).2.2

theorem mark_spec (hh : h = 4 ∨ h = 8) (hq : q < 16 ∧ q / 4 ≠ h / 4)
    (hm : (row h q).mark v) :
    v < (row h q).n ∧ (row h q).color v = (row h q).color (row h q).x :=
  of_decide_eq_true (List.all_eq_true.mp (checked hh hq).2.1 v ((Row.mem_marks _ _).mpr hm))

theorem mark_color (hh : h = 4 ∨ h = 8) (hq : q < 16 ∧ q / 4 ≠ h / 4)
    (hm : (row h q).mark v) : (row h q).color v = (row h q).color (row h q).x :=
  (mark_spec hh hq hm).2

theorem degree_bound (hh : h = 4 ∨ h = 8) (hq : q < 16 ∧ q / 4 ≠ h / 4)
    (hv : v < (row h q).n) : (row h q).degreeWithSpoke v ≤ 4 :=
  of_decide_eq_true (List.all_eq_true.mp (checked hh hq).2.2.1 v (List.mem_range.mpr hv))

theorem row_spec (hh : h = 4 ∨ h = 8) (hq : q < 16 ∧ q / 4 ≠ h / 4) :
    let r := row h q
    r.n ≤ 43 ∧ r.colors.length = r.n ∧ r.marks.Nodup ∧
    r.marks.length = (if q < 4 then 4 else 1) ∧
    r.ys.length = (if q < 4 then 4 else 0) ∧
    (q < 4 → ∀ j : Fin 4, r.ys[j.val]? = some none ↔ j.val = q ^^^ 3) :=
  (checked hh hq).2.2.2

/-- Every nonroot vertex has exactly one parent. -/
theorem Row.unique_parent (r : Row) {v : ℕ} (hv : 0 < v) (hv' : v < r.n) :
    ∃! u, r.link u v := by
  have hi : v - 1 < r.parent.length := by unfold Row.n at hv'; omega
  refine ⟨r.parent[v-1], ⟨hv, List.getElem?_eq_getElem hi⟩, ?_⟩
  exact fun _ h => Option.some.inj (h.2.symm.trans (List.getElem?_eq_getElem hi))

/-- Following links down the tree reaches every listed vertex from the root. -/
theorem root_reachable (hh : h = 4 ∨ h = 8) (hq : q < 16 ∧ q / 4 ≠ h / 4)
    (hv : v < (row h q).n) : Relation.ReflTransGen (row h q).link 0 v := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases hv0 : v = 0
    · subst v; exact .refl
    obtain ⟨u,hu,_⟩ := Row.unique_parent _ (Nat.pos_of_ne_zero hv0) hv
    have lt := (edge_spec hh hq hu).1
    exact (ih u lt (Nat.lt_trans lt hv)).tail hu

/-- Presence in a shared row coincides with the table of exit offsets. -/
theorem exit_position (hh : h = 4 ∨ h = 8) (q j : Fin 4) :
    (row h q.val).ys[j.val]? = some none ↔ Exits.table h q j = none := by
  have hq : q.val < 16 ∧ q.val / 4 ≠ h / 4 := by omega
  rw [(row_spec hh hq).2.2.2.2.2 q.isLt j, Exits.missing hh]

private def children (p : List ℕ) (v : ℕ) : List ℕ :=
  ((List.range p.length).filter fun i => p[i]? == some v).map Nat.succ

private theorem children_length (p : List ℕ) (v : ℕ) :
    (children p v).length = p.count v := by
  simp only [children, List.length_map]
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.count_cons]
    simp only [List.filter_map, Function.comp_def, List.getElem?_cons_succ]
    by_cases eq : x = v <;> simp [eq,ih]

private theorem children_mem (r : Row) (u v : ℕ) :
    u ∈ children r.parent v ↔ r.link v u := by
  cases u with
  | zero => simp [children, Row.link]
  | succ i =>
    simp [children, Row.link]
    exact fun e => (List.getElem?_eq_some_iff.mp e).choose

/-- Neighbors from the tree only. -/
def Row.neighbors (r : Row) (v : ℕ) : Finset ℕ :=
  (children r.parent v ++ if v = 0 then [] else r.parent[v-1]?.toList).toFinset

theorem Row.mem_neighbors (r : Row) (u v : ℕ) :
    u ∈ r.neighbors v ↔ r.link v u ∨ r.link u v := by
  simp only [neighbors, List.mem_toFinset, List.mem_append, children_mem]
  by_cases hv : v = 0
  · simp [hv, Row.link]
  · rw [if_neg hv, Option.mem_toList]
    simp [Row.link, Nat.pos_of_ne_zero hv]

/-- The count bounds the actual undirected neighborhood plus a spoke at each
marked vertex. -/
theorem neighbor_bound (hh : h = 4 ∨ h = 8) (hq : q < 16 ∧ q / 4 ≠ h / 4)
    (hv : v < (row h q).n) :
    let r := row h q
    (r.neighbors v).card + (if v ∈ r.marks then 1 else 0) ≤ 4 := by
  let r := row h q
  apply Nat.le_trans _ (degree_bound hh hq hv)
  apply Nat.add_le_add_right
  apply Nat.le_trans (List.toFinset_card_le _)
  rw [List.length_append, children_length]
  apply Nat.add_le_add_left
  split
  · exact le_rfl
  · cases r.parent[v-1]? <;> simp

end PAK.Data
