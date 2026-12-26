import Lax783278.Grundy
import Lax783278.Passes
import Mathlib.Tactic

namespace Lax783278Proofs

open Lax783278 ArcKayles Grundy

private theorem move_smaller {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (e : V × V) (he : e ∈ moves G S) :
    (remove S e.1 e.2).card < S.card := by
  classical
  have h := (Finset.mem_filter.mp he).1
  exact lt_of_le_of_lt Finset.card_erase_le
    (Finset.card_erase_lt_of_mem (Finset.mem_product.mp h).1)

private theorem winningAfter_stable {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (k l : ℕ) (S : Finset V) (hk : S.card ≤ k) (hl : S.card ≤ l) :
    WinningAfter G k S ↔ WinningAfter G l S := by
  classical
  induction k generalizing l S with
  | zero =>
    have hs : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst S
    cases l <;> simp [WinningAfter, moves]
  | succ k ih =>
    cases l with
    | zero =>
      have hs : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hl)
      subst S
      simp [WinningAfter, moves]
    | succ l =>
      simp only [WinningAfter]
      apply exists_congr
      intro e
      apply and_congr_right
      intro he
      have h := move_smaller G S e he
      exact not_congr (ih l _ (by omega) (by omega))

/-- Once the full game tree has been evaluated, the finite-round definition
satisfies the usual recursive winning-position equation. -/
theorem winning_unfold {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    Winning G S ↔ ∃ e ∈ moves G S, ¬ Winning G (remove S e.1 e.2) := by
  classical
  unfold Winning
  rw [winningAfter_stable G S.card (S.card + 1) S (by omega) (by omega)]
  simp only [WinningAfter]
  apply exists_congr
  intro e
  apply and_congr_right
  intro he
  exact not_congr (winningAfter_stable G _ _ _ (Nat.le_of_lt (move_smaller G S e he)) le_rfl)

private theorem valueAfter_stable {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (k l : ℕ) (S : Finset V) (hk : S.card ≤ k) (hl : S.card ≤ l) :
    valueAfter G k S = valueAfter G l S := by
  classical
  induction k generalizing l S with
  | zero =>
    have hs : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst S
    cases l <;> simp [valueAfter, moves, mex]
  | succ k ih =>
    cases l with
    | zero =>
      have hs : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hl)
      subst S
      simp [valueAfter, moves, mex]
    | succ l =>
      simp only [valueAfter]
      congr 1
      apply Finset.image_congr
      intro e he
      have h := move_smaller G S e he
      exact ih l _ (by omega) (by omega)

theorem value_unfold {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    value G S = mex ((moves G S).image fun e => value G (remove S e.1 e.2)) := by
  unfold value
  rw [valueAfter_stable G S.card (S.card + 1) S (by omega) (by omega)]
  simp only [valueAfter]
  congr 1
  apply Finset.image_congr
  intro e he
  exact valueAfter_stable G _ _ _ (Nat.le_of_lt (move_smaller G S e he)) le_rfl

private theorem cnfAfter_stable (φ : PositiveCNF.Formula) (k l : ℕ)
    (U T : Finset (Fin φ.nvars)) (turn : Bool) (hk : U.card ≤ k) (hl : U.card ≤ l) :
    PositiveCNF.TrueWinsAfter φ k U T turn ↔ PositiveCNF.TrueWinsAfter φ l U T turn := by
  induction k generalizing l U T turn with
  | zero =>
    have hs : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst U
    cases l <;> simp [PositiveCNF.TrueWinsAfter]
  | succ k ih =>
    cases l with
    | zero =>
      have hs : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hl)
      subst U
      simp [PositiveCNF.TrueWinsAfter]
    | succ l =>
      have child (x : Fin φ.nvars) (hx : x ∈ U) (T' : Finset (Fin φ.nvars)) (t : Bool) :
          PositiveCNF.TrueWinsAfter φ k (U.erase x) T' t ↔
            PositiveCNF.TrueWinsAfter φ l (U.erase x) T' t := by
        have h := Finset.card_erase_lt_of_mem hx
        exact ih l _ _ _ (by omega) (by omega)
      simp only [PositiveCNF.TrueWinsAfter]
      split_ifs
      · rfl
      · exact exists_congr fun x => and_congr_right fun hx => child x hx _ _
      · exact forall_congr' fun x => forall_congr' fun hx => child x hx _ _

theorem cnf_unfold (φ : PositiveCNF.Formula) (U T : Finset (Fin φ.nvars)) (turn : Bool) :
    PositiveCNF.TrueWins φ U T turn ↔
      if U = ∅ then PositiveCNF.Satisfied φ T
      else if turn then
        ∃ x ∈ U, PositiveCNF.TrueWins φ (U.erase x) (insert x T) false
      else ∀ x ∈ U, PositiveCNF.TrueWins φ (U.erase x) T true := by
  unfold PositiveCNF.TrueWins
  rw [cnfAfter_stable φ U.card (U.card + 1) U T turn (by omega) (by omega)]
  simp only [PositiveCNF.TrueWinsAfter]
  have child (x : Fin φ.nvars) (hx : x ∈ U) (T' : Finset (Fin φ.nvars)) (t : Bool) :
      PositiveCNF.TrueWinsAfter φ U.card (U.erase x) T' t ↔
        PositiveCNF.TrueWinsAfter φ (U.erase x).card (U.erase x) T' t :=
    cnfAfter_stable φ _ _ _ _ _ (Nat.le_of_lt (Finset.card_erase_lt_of_mem hx)) le_rfl
  split_ifs
  · rfl
  · exact exists_congr fun x => and_congr_right fun hx => child x hx _ _
  · exact forall_congr' fun x => forall_congr' fun hx => child x hx _ _

private theorem passesAfter_stable (φ : PositiveCNF.Formula) (k l : ℕ)
    (U T : Finset (Fin φ.nvars)) (turn : Bool) (p : ℕ)
    (hk : U.card + p ≤ k) (hl : U.card + p ≤ l) :
    Passes.TrueWinsAfter φ k U T turn p ↔ Passes.TrueWinsAfter φ l U T turn p := by
  induction k generalizing l U T turn p with
  | zero =>
    have hs : U = ∅ := Finset.card_eq_zero.mp (by omega)
    subst U
    cases l <;> simp [Passes.TrueWinsAfter]
  | succ k ih =>
    cases l with
    | zero =>
      have hs : U = ∅ := Finset.card_eq_zero.mp (by omega)
      subst U
      simp [Passes.TrueWinsAfter]
    | succ l =>
      have child (x : Fin φ.nvars) (hx : x ∈ U) (T' : Finset (Fin φ.nvars)) (t : Bool) :
          Passes.TrueWinsAfter φ k (U.erase x) T' t p ↔
            Passes.TrueWinsAfter φ l (U.erase x) T' t p := by
        have h := Finset.card_erase_lt_of_mem hx
        exact ih l _ _ _ _ (by omega) (by omega)
      have pass (hp : 0 < p) (t : Bool) :
          Passes.TrueWinsAfter φ k U T t (p - 1) ↔
            Passes.TrueWinsAfter φ l U T t (p - 1) :=
        ih l _ _ _ _ (by omega) (by omega)
      simp only [Passes.TrueWinsAfter]
      split_ifs
      · rfl
      · exact or_congr
          (exists_congr fun x => and_congr_right fun hx =>
            exists_congr fun b => child x hx _ _)
          (and_congr_right fun hp => pass hp _)
      · exact and_congr
          (forall_congr' fun x => forall_congr' fun hx =>
            forall_congr' fun b => child x hx _ _)
          (forall_congr' fun hp => pass hp _)

theorem passes_unfold (φ : PositiveCNF.Formula) (U T : Finset (Fin φ.nvars))
    (turn : Bool) (p : ℕ) :
    Passes.TrueWins φ U T turn p ↔
      if U = ∅ then PositiveCNF.Satisfied φ T
      else if turn then
        (∃ x ∈ U, ∃ b : Bool,
          Passes.TrueWins φ (U.erase x) (if b then insert x T else T) false p) ∨
        (0 < p ∧ Passes.TrueWins φ U T false (p - 1))
      else
        (∀ x ∈ U, ∀ b : Bool,
          Passes.TrueWins φ (U.erase x) (if b then insert x T else T) true p) ∧
        (0 < p → Passes.TrueWins φ U T true (p - 1)) := by
  unfold Passes.TrueWins
  rw [passesAfter_stable φ (U.card + p) (U.card + p + 1) U T turn p (by omega) (by omega)]
  simp only [Passes.TrueWinsAfter]
  have child (x : Fin φ.nvars) (hx : x ∈ U) (T' : Finset (Fin φ.nvars)) (t : Bool) :
      Passes.TrueWinsAfter φ (U.card + p) (U.erase x) T' t p ↔
        Passes.TrueWinsAfter φ ((U.erase x).card + p) (U.erase x) T' t p := by
    have h := Finset.card_erase_lt_of_mem hx
    exact passesAfter_stable φ _ _ _ _ _ _ (by omega) le_rfl
  have pass (hp : 0 < p) (t : Bool) :
      Passes.TrueWinsAfter φ (U.card + p) U T t (p - 1) ↔
        Passes.TrueWinsAfter φ (U.card + (p - 1)) U T t (p - 1) :=
    passesAfter_stable φ _ _ _ _ _ _ (by omega) le_rfl
  split_ifs
  · rfl
  · exact or_congr
      (exists_congr fun x => and_congr_right fun hx =>
        exists_congr fun b => child x hx _ _)
      (and_congr_right fun hp => pass hp _)
  · exact and_congr
      (forall_congr' fun x => forall_congr' fun hx =>
        forall_congr' fun b => child x hx _ _)
      (forall_congr' fun hp => pass hp _)

end Lax783278Proofs
