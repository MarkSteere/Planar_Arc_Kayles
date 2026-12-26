import PAK.Potentials

/-!
# Distances between marks in the eight shared trees

Planar Bipartite Arc Kayles, version 2.1.1, page 4, Tree lemma item 5.
Each exit supplies an integer potential. It vanishes at that exit,
changes by at most one across every parent edge, and is at least four
at x and at least eight at each other exit. These facts bound *all*
walks. Two explicit shortest walks witness the sharp cases.
-/

namespace PAK.Distances
open Data

/-- An undirected walk of exactly n edges in the parent list. -/
inductive Walk (r : Row) : ℕ → ℕ → ℕ → Prop where
  | nil (u) : Walk r u u 0
  | step {u v w n} (edge : r.link u v ∨ r.link v u) (rest : Walk r v w n) :
      Walk r u w (n + 1)

def potential (h q j v : ℕ) : ℕ := (hints h q j)[v]?.getD 0

private def edgeCheck (r : Row) (p : ℕ → ℕ) : Bool :=
  (List.range r.parent.length).all fun i =>
    let u := r.parent[i]?.getD 0
    decide (p u ≤ p (i+1) + 1 ∧ p (i+1) ≤ p u + 1)

private def separated (r : Row) (j : ℕ) (p : ℕ → ℕ) (i : ℕ) : Bool :=
  match r.ys[i]?.join with
  | none => true
  | some z => decide (i = j ∨ 8 ≤ p z)

private def check (r : Row) (j : ℕ) (p : ℕ → ℕ) : Bool :=
  match r.ys[j]?.join with
  | none => true
  | some y => edgeCheck r p && decide (p y = 0 ∧ 4 ≤ p r.x) &&
      (List.range 4).all (separated r j p)

private theorem checked (h : ℕ) (hh : h = 4 ∨ h = 8) :
    ∀ q j : Fin 4, check (row h q) j (potential h q j) = true := by
  rcases hh with rfl | rfl <;> decide +kernel

private theorem edge_bound {r : Row} {p : ℕ → ℕ} (hc : edgeCheck r p = true)
    {u v : ℕ} (he : r.link u v) : p u ≤ p v + 1 ∧ p v ≤ p u + 1 := by
  obtain ⟨hv, hu⟩ := he
  have hi := (List.getElem?_eq_some_iff.mp hu).choose
  have h := List.all_eq_true.mp hc (v-1) (List.mem_range.mpr hi)
  simpa only [hu, Option.getD_some, Nat.sub_add_cancel hv, decide_eq_true_eq] using h

private theorem walk_bound {r : Row} {p : ℕ → ℕ} (hc : edgeCheck r p = true)
    {u v n : ℕ} (hw : Walk r u v n) : p u ≤ p v + n := by
  induction hw with
  | nil => simp
  | @step x y z k e _ ih =>
    have step : p x ≤ p y + 1 := e.elim
      (fun h => (edge_bound hc h).1) (fun h => (edge_bound hc h).2)
    omega

variable {h : ℕ} (hh : h = 4 ∨ h = 8) {q i j : Fin 4} {y z n : ℕ}

include hh

/-- A single exit potential yields lower bounds on walks to that exit. -/
private theorem bounds (hy : (row h q).ys[j.val]? = some (some y)) :
    (∀ u m, Walk (row h q) u y m → potential h q j u ≤ m) ∧
    4 ≤ potential h q j (row h q).x ∧
    ∀ a : Fin 4, ∀ b, a ≠ j → (row h q).ys[a.val]? = some (some b) →
      8 ≤ potential h q j b := by
  have hc := checked h hh q j
  unfold check at hc
  rw [hy] at hc
  let p := potential h q j
  change (edgeCheck (row h q) p && decide (p y = 0 ∧ 4 ≤ p (row h q).x) &&
    (List.range 4).all (separated (row h q) j p)) = true at hc
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨he, hy', hx⟩, hall⟩ := hc
  refine ⟨fun u m hw => ?_, hx, ?_⟩
  · simpa only [hy', Nat.zero_add] using walk_bound he hw
  · intro a b hne hb
    have good := List.all_eq_true.mp hall a.val (List.mem_range.mpr a.isLt)
    have hne' : a.val ≠ j.val := fun h => hne (Fin.ext h)
    unfold separated at good
    rw [hb] at good
    change decide (a.val = j.val ∨ 8 ≤ p b) = true at good
    exact (of_decide_eq_true good).resolve_left hne'

theorem entrance_exit (hy : (row h q).ys[j.val]? = some (some y))
    (hw : Walk (row h q) (row h q).x y n) : 4 ≤ n :=
  (bounds hh hy).2.1.trans ((bounds hh hy).1 _ _ hw)

theorem exit_exit (hne : i ≠ j) (hz : (row h q).ys[i.val]? = some (some z))
    (hy : (row h q).ys[j.val]? = some (some y))
    (hw : Walk (row h q) z y n) : 8 ≤ n :=
  ((bounds hh hy).2.2 i z hne hz).trans ((bounds hh hy).1 _ _ hw)

/-- At q = 3, y₁ and y₂ exist and the minimum walk length between them is 8. -/
theorem sharp :
    ∃ u v, (row h 3).ys[1]? = some (some u) ∧ (row h 3).ys[2]? = some (some v) ∧
      Walk (row h 3) u v 8 ∧ (∀ m, Walk (row h 3) u v m → 8 ≤ m) := by
  suffices w : ∃ u v, (row h 3).ys[1]? = some (some u) ∧
      (row h 3).ys[2]? = some (some v) ∧ Walk (row h 3) u v 8 by
    obtain ⟨u, v, hu, hv, hw⟩ := w
    exact ⟨u, v, hu, hv, hw, fun _ hwalk =>
      exit_exit hh (q := 3) (i := 1) (j := 2) (by decide) hu hv hwalk⟩
  rcases hh with rfl | rfl
  · refine ⟨28, 33, rfl, rfl, .step (v := 27) ?_ (.step (v := 26) ?_ (.step (v := 25) ?_
      (.step (v := 24) ?_ (.step (v := 30) ?_ (.step (v := 31) ?_
      (.step (v := 32) ?_ (.step ?_ (.nil 33))))))))⟩ <;>
      unfold Row.link <;> decide +kernel
  · refine ⟨5, 19, rfl, rfl, .step (v := 4) ?_ (.step (v := 3) ?_ (.step (v := 2) ?_
      (.step (v := 1) ?_ (.step (v := 0) ?_ (.step (v := 17) ?_
      (.step (v := 18) ?_ (.step ?_ (.nil 19))))))))⟩ <;>
      unfold Row.link <;> decide +kernel

end PAK.Distances
