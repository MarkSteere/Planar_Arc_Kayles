import Lax512824Proofs.GeoRoles.WinDefs

/-! Fuel and marks. The tools through marks were contributed by Claude. -/

namespace Lax512824Proofs.GeoRoles.WinnerReview
open Lax512824Proofs.GeoRoles.DrawingReview

/-- Every arc ends at a listed role. See `Matrix.arc_ends` for `f.diagram` and `arc_endpoints` for `build w`.
Without it (T2) below fails:  take a diagram with one arc and no listed role. -/
def Closed (g : Diagram) : Prop := ∀ e ∈ g.arcs, e.2 ∈ g.roles

/-- The number of listed roles without a mark. -/
def unmarked (g : Diagram) (s : List Role) : Nat :=
  (g.roles.filter fun r => decide (r ∉ s)).length

theorem filter_lt {α : Type} (p q : α → Bool) (l : List α) (h : ∀ r, q r = true → p r = true)
    (y : α) (hy : y ∈ l) (hp : p y = true) (hq : q y = false) :
    (l.filter q).length < (l.filter p).length := by
  induction l with
  | nil => cases hy
  | cons a t ih =>
    have hle : (t.filter q).length ≤ (t.filter p).length := by
      clear ih hy
      induction t with
      | nil => exact Nat.le_refl _
      | cons b u ihu =>
        simp only [List.filter_cons]
        cases hqb : q b with
        | false => cases hpb : p b <;> simp <;> omega
        | true => simp [h b hqb]; omega
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hy with rfl | hy'
    · simp [hp, hq]; omega
    · have := ih hy'
      cases hqa : q a with
      | false => cases hpa : p a <;> simp <;> omega
      | true => simp [h a hqa]; omega

theorem unmarked_step (g : Diagram) (hc : Closed g) (x y : Role) (s : List Role)
    (h : legal g x s y) : unmarked g (y :: s) < unmarked g s := by
  unfold unmarked
  refine filter_lt _ _ _ (fun r hr => ?_) y (hc _ h.1) (by simpa using h.2) (by simp)
  simp only [decide_eq_true_eq, List.mem_cons, not_or] at hr ⊢
  exact hr.2

/-- (T1) Fuel beyond the number of unmarked listed roles changes nothing. -/
theorem fuel (g : Diagram) (hc : Closed g) : ∀ (n k : Nat) (x : Role) (s : List Role),
    unmarked g s ≤ n → unmarked g s ≤ k → (winAfter g n x s ↔ winAfter g k x s)
  | 0, 0, _, _, _, _ => Iff.rfl
  | 0, k+1, x, s, hn, _ => by
    simp only [winAfter, false_iff, not_exists, not_and]
    intro y hy
    have := unmarked_step g hc x y s hy
    omega
  | n+1, 0, x, s, _, hk => by
    simp only [winAfter, iff_false, not_exists, not_and]
    intro y hy
    have := unmarked_step g hc x y s hy
    omega
  | n+1, k+1, x, s, hn, hk => by
    simp only [winAfter]
    constructor
    · rintro ⟨y, hy, hw⟩
      have := unmarked_step g hc x y s hy
      exact ⟨y, hy, fun h => hw ((fuel g hc n k y (y :: s) (by omega) (by omega)).mpr h)⟩
    · rintro ⟨y, hy, hw⟩
      have := unmarked_step g hc x y s hy
      exact ⟨y, hy, fun h => hw ((fuel g hc n k y (y :: s) (by omega) (by omega)).mp h)⟩

theorem unmarked_le (g : Diagram) (s : List Role) : unmarked g s ≤ g.roles.length :=
  List.length_filter_le _ _

/-- (T2) One forced step exchanges the two players. -/
theorem forced_step (g : Diagram) (hc : Closed g) (x y : Role) (s : List Role)
    (h : ∀ z, legal g x s z ↔ z = y) : wins g x s ↔ ¬ wins g y (y :: s) := by
  have hy : legal g x s y := (h y).mpr rfl
  have hlt := unmarked_step g hc x y s hy
  have hle := unmarked_le g s
  unfold wins
  obtain ⟨m, hm⟩ : ∃ m, g.roles.length = m + 1 := ⟨g.roles.length - 1, by omega⟩
  have hf := fuel g hc m (m+1) y (y :: s) (by omega) (by omega)
  rw [hm]
  constructor
  · intro hw
    simp only [winAfter] at hw
    obtain ⟨z, hz, hw⟩ := hw
    have : z = y := (h z).mp hz
    subst this
    exact fun hn => hw (hf.mpr hn)
  · intro hn
    simp only [winAfter]
    exact ⟨y, hy, fun hw => hn (hf.mp hw)⟩

/-- (T3) After a forced line that ends without a move, the mover wins exactly for odd length. -/
theorem forced_line (g : Diagram) (hc : Closed g) : ∀ (p : List Role) (x : Role) (s : List Role),
    forced g x s p → (wins g x s ↔ p.length % 2 = 1)
  | [], x, s, h => by
    simp only [forced] at h
    have : ¬ wins g x s := by
      unfold wins
      cases g.roles.length with
      | zero => simp [winAfter]
      | succ n =>
        simp only [winAfter, not_exists, not_and]
        exact fun y hy => absurd hy (h y)
    simp [this]
  | y :: ys, x, s, h => by
    simp only [forced] at h
    rw [forced_step g hc x y s h.1, forced_line g hc ys y (y :: s) h.2]
    simp only [List.length_cons]
    omega

/-- (T4) Only the set of marked roles matters, not the list. -/
theorem marks (g : Diagram) : ∀ (n : Nat) (x : Role) (s t : List Role),
    (∀ r, r ∈ s ↔ r ∈ t) → (winAfter g n x s ↔ winAfter g n x t)
  | 0, _, _, _, _ => Iff.rfl
  | n+1, x, s, t, h => by
    simp only [winAfter, legal]
    have hc : ∀ y r, r ∈ y :: s ↔ r ∈ y :: t := fun y r => by
      simp only [List.mem_cons, h r]
    constructor
    · rintro ⟨y, ⟨ha, hs⟩, hw⟩
      exact ⟨y, ⟨ha, fun ht => hs ((h y).mpr ht)⟩,
        fun hn => hw ((marks g n y (y :: s) (y :: t) (hc y)).mpr hn)⟩
    · rintro ⟨y, ⟨ha, ht⟩, hw⟩
      exact ⟨y, ⟨ha, fun hs => ht ((h y).mp hs)⟩,
        fun hn => hw ((marks g n y (y :: s) (y :: t) (hc y)).mp hn)⟩

theorem closed (f : Matrix) : Closed f.diagram := fun _ he => (f.arc_ends he).2

theorem wins_iff (f : Matrix) (x : Role) (s : List Role) :
    wins f.diagram x s ↔ ∃ y, legal f.diagram x s y ∧ ¬ wins f.diagram y (y::s) := by
  exact fuel f.diagram (closed f) f.diagram.roles.length (f.diagram.roles.length + 1) x s
    (unmarked_le ..) (Nat.le_succ_of_le (unmarked_le ..))

theorem wins_marks (g : Diagram) (x : Role) (s t : List Role) (h : ∀ r, r ∈ s ↔ r ∈ t) :
    wins g x s ↔ wins g x t := marks g _ x s t h

end Lax512824Proofs.GeoRoles.WinnerReview
