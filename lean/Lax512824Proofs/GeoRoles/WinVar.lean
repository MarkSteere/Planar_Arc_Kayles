import Lax512824Proofs.GeoRoles.WinVarLists
import Lax512824Proofs.GeoRoles.WinBaseFork
import Lax512824Proofs.GeoRoles.WinRow

/-!
The circle player chooses at even forks and tries to refute the formula.
Evaluate every forced run from this player's perspective. Each forced move
changes the color and the mover, so the result for the circle player stays
the same all the way to the next fork or the first clause selector.
-/

namespace Lax512824Proofs.GeoRoles.WinnerReview
open Lax512824Proofs.GeoRoles.DrawingReview

private def moverAt (f : Matrix) (p : List Base) (x : Base) : Prop :=
  wins f.diagram (br x) ((p ++ [x]).map br)

private def circleAt (f : Matrix) (p : List Base) (x : Base) : Prop :=
  if x.square then ¬ moverAt f p x else moverAt f p x

private theorem reappend (f : Matrix) (p : List Base) (x : Base) :
    wins f.diagram (br x) (br x :: p.map br) ↔ moverAt f p x := by
  refine wins_marks _ _ _ _ (fun r => ?_)
  simp only [List.mem_cons, List.map_append, List.mem_append, List.map_cons, List.map_nil,
    List.not_mem_nil, false_or, or_comm]

private theorem fresh_head {p : List Base} {y : Base} {ys : List Base}
    (hp : (p ++ y :: ys).Nodup) : br y ∉ p.map br := by
  intro hy
  obtain ⟨z, hz, eq⟩ := List.mem_map.mp hy
  exact (List.nodup_append.mp hp).2.2 _ hz y (by simp) (Site.base.inj (Role.site.inj eq))

private def inside (x : Base) : Prop :=
    (∀ i, x ≠ .fork i) ∧ (∀ j, x ≠ .clause j) ∧ (∀ o, x ≠ .pick o)

private theorem circle_step (f : Matrix) {p : List Base} {x y : Base}
    (hx : inside x) (ha : (x,y) ∈ f.baseEdges)
    (hf : br y ∉ (p ++ [x]).map br) :
    circleAt f p x ↔ circleAt f (p ++ [x]) y := by
  have hl (z : Role) : legal f.diagram (br x) ((p ++ [x]).map br) z ↔ z = br y := by
    rw [legal, base_arc_unique f hx.1 hx.2.1 hx.2.2 ha]
    exact ⟨And.left, by rintro rfl; exact ⟨rfl,hf⟩⟩
  have hm : moverAt f p x ↔ ¬ moverAt f (p ++ [x]) y := by
    unfold moverAt
    rw [forced_step _ (closed f) _ _ _ hl]
    exact not_congr (reappend ..)
  have hcol : x.square ≠ y.square := base_colors _ _ ha
  unfold circleAt
  cases hx' : x.square <;> cases hy' : y.square <;>
    simp [hx', hy', hm] at hcol ⊢

/-- A chain of forced base steps preserves the result for the circle player. -/
private theorem circle_chain (f : Matrix) {p : List Base} {x y : Base} (xs : List Base)
    (hx : ∀ z ∈ x :: xs, inside z)
    (ha : ∀ e ∈ steps (x :: xs ++ [y]), e ∈ f.baseEdges)
    (hp : (p ++ (x :: xs ++ [y])).Nodup) :
    circleAt f p x ↔ circleAt f (p ++ x :: xs) y := by
  induction xs generalizing p x with
  | nil =>
    apply circle_step f (hx x (by simp)) (ha (x,y) (by simp [steps]))
    exact fresh_head (ys := []) (by simpa [List.append_assoc] using hp)
  | cons t ts ih =>
    have edge : (x,t) ∈ f.baseEdges := ha (x,t) (List.mem_cons_self ..)
    have hp' : ((p ++ [x]) ++ (t :: ts ++ [y])).Nodup := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hp
    rw [circle_step f (hx x (by simp)) edge (fresh_head hp')]
    have htail (e) (he : e ∈ steps (t :: ts ++ [y])) : e ∈ f.baseEdges :=
      ha e (List.mem_cons_of_mem _ he)
    rw [ih (fun z hz => hx z (List.mem_cons_of_mem _ hz)) htail hp']
    simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem head_exists (f : Matrix) (v : Nat) (b : Bool) :
    ∃ y, (f.branch v b ++ [Base.merge v]).head? = some y := by
  cases f.branch v b <;> exact ⟨_,rfl⟩

private theorem branch_result (f : Matrix) (a : Nat → Bool) {v : Nat}
    (hv : v < 2 * f.rounds) {b : Bool} {y : Base}
    (hy : (f.branch v b ++ [Base.merge v]).head? = some y) :
    let p := chosen f a v ++ [Base.fork v]
    let a' := fun i => if i = v then b else a i
    br y ∉ p.map br ∧
    (circleAt f p y ↔ circleAt f (chosen f a' (v+1)) (station f (v+1))) ∧
    y.square ≠ (Base.fork v).square := by
  obtain ⟨ys, eq⟩ := List.head?_eq_some_iff.mp hy
  let p := chosen f a v ++ [Base.fork v]
  let a' := fun i => if i = v then b else a i
  let z := station f (v+1)
  let ts := ys ++ bridgeList v
  have he : chosen f a' (v+1) = p ++ y :: ts := by
    rw [chosen_step, eq]
    rfl
  have nd : (p ++ (y :: ts ++ [z])).Nodup := by
    have h := station_simple f a' (v+1) hv
    rw [he, List.append_assoc] at h
    exact h
  have arcs := ring_steps f (v := v) (List.mem_range.mpr hv) b
  rw [eq] at arcs
  have hfirst : (Base.fork v,y) ∈ f.baseEdges := arcs _ (List.mem_cons_self ..)
  refine ⟨fresh_head nd, ?_, Ne.symm (base_colors f _ hfirst)⟩
  rw [he]
  apply circle_chain f ts _ _ nd
  · intro x hx
    apply ring_internal f v b
    rw [eq]
    exact hx
  · exact fun e he => arcs _ (List.mem_cons_of_mem _ he)

/-- The current mover chooses a sign. The circle player wants the next position
to favor circles, and the square player wants it to favor squares. -/
private theorem fork_result (f : Matrix) (a : Nat → Bool) {v : Nat}
    (hv : v < 2 * f.rounds) :
    let next := fun b => circleAt f (chosen f (fun i => if i = v then b else a i) (v+1))
      (station f (v+1))
    moverAt f (chosen f a v) (.fork v) ↔
      ∃ b, if v % 2 = 0 then next b else ¬ next b := by
  intro next
  let p := chosen f a v ++ [Base.fork v]
  have hopt (b : Bool) (y : Base) (hy : (f.branch v b ++ [Base.merge v]).head? = some y) :
      br y ∉ p.map br ∧ ((¬ wins f.diagram (br y) (br y :: p.map br)) ↔
        if v % 2 = 0 then next b else ¬ next b) := by
    obtain ⟨hf, he, hc⟩ := branch_result f a hv hy
    refine ⟨hf, ?_⟩
    change circleAt f p y ↔ next b at he
    rw [reappend, ← he]
    unfold circleAt
    change y.square ≠ (v % 2 == 1) at hc
    by_cases h : v % 2 = 0
    · simp [h] at hc ⊢
      exact hc
    · have e : v % 2 = 1 := by omega
      simp [e] at hc
      simp [e, hc]
  have ha := fork_out f (v := v) (List.mem_range.mpr hv)
  rw [moverAt, wins_iff]
  constructor
  · rintro ⟨z, ⟨hz, _⟩, hw⟩
    obtain ⟨b, y, hy, rfl⟩ := (ha z).mp hz
    exact ⟨b, (hopt b y hy).2.mp hw⟩
  · rintro ⟨b, hw⟩
    obtain ⟨y, hy⟩ := head_exists f v b
    have ho := hopt b y hy
    exact ⟨br y, ⟨(ha _).mpr ⟨b, y, hy, rfl⟩, ho.1⟩, ho.2.mpr hw⟩

private theorem circle_result (f : Matrix) (k : Nat) (a : Nat → Bool) (v : Nat)
    (hk : v + k = 2 * f.rounds) :
    circleAt f (chosen f a v) (station f v) ↔ refutes f k v a := by
  induction k generalizing a v with
  | zero =>
    rw [Nat.add_zero] at hk
    subst v
    have hr := m1 f a 0 (by omega)
    simpa [circleAt, station, Base.square, moverAt, chosen, refutes, falsified,
      seenAtClause, assigned, Matrix.variables] using hr
  | succ k ih =>
    have hv : v < 2 * f.rounds := by omega
    have hn := ih (v := v+1) (hk := by omega)
    have hr := fork_result f a hv
    dsimp only at hr
    rw [station, if_pos hv, circleAt, hr, refutes]
    by_cases h : v % 2 = 0
    · simp [h, Base.square, hn]
    · have e : v % 2 = 1 := by omega
      simp [Base.square, e, hn]

theorem m2 : ∀ (f : Matrix) (a : Nat → Bool) (v : Nat), v ≤ 2 * f.rounds →
  (wins f.diagram (br (station f v)) ((chosen f a v ++ [station f v]).map br) ↔
    (if v % 2 = 0 then refutes f (2 * f.rounds - v) v a
     else ¬ refutes f (2 * f.rounds - v) v a)) := by
  intro f a v hv
  have hr := circle_result f (2 * f.rounds - v) a v (by omega)
  have hs : (station f v).square = (v % 2 == 1) := by
    unfold station
    split
    · rfl
    · have h : v % 2 ≠ 1 := by omega
      simp [Base.square, h]
  rw [← hr, circleAt, hs, moverAt]
  by_cases h : v % 2 = 0
  · simp [h]
  · have e : v % 2 = 1 := by omega
    simp [e]

/-- The first marked vertex is the first fork or, at zero rounds, clause zero. -/
theorem first_station (f : Matrix) :
    f.diagram.roles.head? = some (br (station f 0)) := by
  have he : ∃ xs, f.order = station f 0 :: xs := by
    unfold Matrix.order Matrix.variables station
    cases n : 2 * f.rounds with
    | zero =>
      have hp : 0 < max 1 f.count := by omega
      unfold Matrix.selectors
      cases h : max 1 f.count with
      | zero => omega
      | succ k =>
        rw [List.range_succ_eq_map]
        exact ⟨_, rfl⟩
    | succ k =>
      rw [List.range_succ_eq_map]
      exact ⟨_, rfl⟩
  obtain ⟨xs, hx⟩ := he
  unfold Diagram.roles
  rw [show f.diagram.order = f.order from rfl, hx]
  rfl

end Lax512824Proofs.GeoRoles.WinnerReview
