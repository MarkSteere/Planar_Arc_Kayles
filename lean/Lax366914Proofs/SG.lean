import Lax366914.NodeKayles
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Set.Finite.Basic

namespace Lax366914Proofs.SG

open scoped Classical
open Lax366914.NodeKayles
open Lax783278.Grundy (mex)

variable {V W : Type}

theorem mex_not_mem (A : Finset ℕ) : mex A ∉ A :=
  Nat.sInf_mem A.exists_notMem

theorem mem_of_lt_mex {A : Finset ℕ} {n : ℕ} (h : n < mex A) : n ∈ A := by
  by_contra hn
  exact h.not_ge (Nat.sInf_le hn)

theorem mex_eq {A : Finset ℕ} {n : ℕ} (h : n ∉ A) (hl : ∀ k < n, k ∈ A) :
    mex A = n := by
  exact Nat.le_antisymm (Nat.sInf_le h) (Nat.le_of_not_gt fun hlt =>
    mex_not_mem A (hl _ hlt))

theorem mex_ne_zero_iff (A : Finset ℕ) : mex A ≠ 0 ↔ 0 ∈ A := by
  refine ⟨fun h => mem_of_lt_mex (Nat.pos_of_ne_zero h), ?_⟩
  intro hm he
  exact mex_not_mem A (he ▸ hm : mex A ∈ A)

private theorem win_after_iff (G : SimpleGraph V) (r : ℕ) (S : Finset V) :
    WinningAfter G r S ↔ valueAfter G r S ≠ 0 := by
  induction r generalizing S with
  | zero => simp [WinningAfter, valueAfter]
  | succ r ih =>
    rw [WinningAfter, valueAfter, mex_ne_zero_iff, Finset.mem_image]
    simp only [ih, ne_eq, not_not]

/--
---
conclusion: Lax366914.NodeKayles.winning_iff
---
For each horizon the victory predicate asks whether a move leads to
a losing position. Inductively this means that zero is an option,
which is equivalent to a nonzero minimum excluded value.
-/
theorem winning_iff (G : SimpleGraph V) (S : Finset V) :
    Winning G S ↔ value G S ≠ 0 :=
  win_after_iff G S.card S

theorem move_sub (G : SimpleGraph V) (S : Finset V) (v : V) : move G S v ⊆ S :=
  Finset.filter_subset _ _

theorem move_lt (G : SimpleGraph V) (S : Finset V) (v : V) (hv : v ∈ S) :
    (move G S v).card < S.card := by
  refine Finset.card_lt_card ⟨move_sub G S v, fun hh => ?_⟩
  exact (Finset.mem_filter.mp (hh hv)).2.1 rfl

private theorem stable (G : SimpleGraph V) (r : ℕ) (S : Finset V) (h : S.card ≤ r) :
    valueAfter G (r+1) S = valueAfter G r S := by
  induction r generalizing S with
  | zero =>
    have hn := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    subst S
    rw [valueAfter, valueAfter, Finset.image_empty]
    exact mex_eq (Finset.notMem_empty 0) (by simp)
  | succ r ih =>
    rw [valueAfter, valueAfter]
    exact congrArg mex (Finset.image_congr fun v hv => ih _
      (Nat.le_of_lt_succ (lt_of_lt_of_le (move_lt G S v hv) h)))

theorem after_eq_value (G : SimpleGraph V) (S : Finset V) {r : ℕ} (h : S.card ≤ r) :
    valueAfter G r S = value G S := by
  induction r, h using Nat.le_induction with
  | base => rfl
  | succ r hr ih => exact (stable G r S hr).trans ih

theorem value_eq_mex (G : SimpleGraph V) (S : Finset V) :
    value G S = mex (options G S) := by
  rw [← after_eq_value G S (Nat.le_succ S.card), valueAfter]
  exact congrArg mex (Finset.image_congr fun v hv =>
    after_eq_value G _ (move_lt G S v hv).le)

theorem value_ne (G : SimpleGraph V) (S : Finset V) (v : V) (hv : v ∈ S) :
    value G (move G S v) ≠ value G S := by
  rw [value_eq_mex G S]
  intro he
  exact mex_not_mem (options G S) (Finset.mem_image.mpr ⟨v, hv, he⟩)

theorem reachable (G : SimpleGraph V) (S : Finset V) {k : ℕ} (h : k < value G S) :
    ∃ v ∈ S, value G (move G S v) = k := by
  rw [value_eq_mex] at h
  exact Finset.mem_image.mp (mem_of_lt_mex h)

theorem mex_le_card (A : Finset ℕ) : mex A ≤ A.card := by
  have h : Finset.range (mex A) ⊆ A := fun _ hi => mem_of_lt_mex (Finset.mem_range.mp hi)
  simpa using Finset.card_le_card h

private theorem move_left [DecidableEq V] (G : SimpleGraph V) (S T : Finset V)
    (hd : Disjoint S T) (ha : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) (v : V) (hv : v ∈ S) :
    move G (S ∪ T) v = move G S v ∪ T := by
  have hkeep : move G T v = T := by
    ext w
    simp only [move, Finset.mem_filter, and_iff_left_iff_imp]
    intro hw
    exact ⟨fun he => Finset.disjoint_left.mp hd hv (he ▸ hw), ha v hv w hw⟩
  unfold move at hkeep ⊢
  rw [Finset.filter_union, hkeep]

/-- The components of a position with no edges between them add by XOR. -/
theorem value_union [DecidableEq V] (G : SimpleGraph V) (S T : Finset V)
    (hd : Disjoint S T) (ha : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) :
    value G (S ∪ T) = value G S ^^^ value G T := by
  induction hz : S.card + T.card using Nat.strong_induction_on generalizing S T with
  | h n ih =>
    have left (v : V) (hv : v ∈ S) :
        value G (move G (S ∪ T) v) = value G (move G S v) ^^^ value G T := by
      rw [move_left G S T hd ha v hv]
      exact ih _ (hz ▸ Nat.add_lt_add_right (move_lt G S v hv) T.card)
        _ _ (hd.mono_left (move_sub G S v)) (fun x hx => ha x (move_sub G S v hx)) rfl
    have right (v : V) (hv : v ∈ T) :
        value G (move G (S ∪ T) v) = value G S ^^^ value G (move G T v) := by
      have ha' : ∀ x ∈ T, ∀ y ∈ S, ¬ G.Adj x y :=
        fun x hx y hy hadj => ha y hy x hx hadj.symm
      rw [Finset.union_comm S T, move_left G T S hd.symm ha' v hv, Finset.union_comm]
      exact ih _ (hz ▸ Nat.add_lt_add_left (move_lt G T v hv) S.card)
        _ _ (hd.mono_right (move_sub G T v))
        (fun x hx y hy => ha x hx y (move_sub G T v hy)) rfl
    rw [value_eq_mex]
    apply mex_eq
    · intro hm
      obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hm
      change value G (move G (S ∪ T) v) = _ at he
      rcases Finset.mem_union.mp hv with hv | hv
      · rw [left v hv] at he
        exact value_ne G S v hv (by simpa only [Nat.xor_xor_cancel_right] using congrArg (fun x => x ^^^ value G T) he)
      · rw [right v hv] at he
        exact value_ne G T v hv (by simpa only [Nat.xor_xor_cancel_left] using congrArg (fun x => value G S ^^^ x) he)
    · intro k hk
      apply Finset.mem_image.mpr
      rcases Nat.lt_xor_cases hk with hl | hr
      · obtain ⟨v, hv, he⟩ := reachable G S hl
        refine ⟨v, Finset.mem_union_left _ hv, ?_⟩
        exact (left v hv).trans (by rw [he, Nat.xor_xor_cancel_right])
      · obtain ⟨v, hv, he⟩ := reachable G T hr
        refine ⟨v, Finset.mem_union_right _ hv, ?_⟩
        exact (right v hv).trans (by rw [he, Nat.xor_comm (value G S), Nat.xor_xor_cancel_right])

/-- Restricting a bijection to the sites still alive after a move
preserves all options. The ambient vertex types may be different. -/
theorem options_iso (G : SimpleGraph V) (H : SimpleGraph W) (S : Finset V) (T : Finset W)
    (f : V → W) (hf : ∀ x ∈ S, f x ∈ T)
    (hi : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y)
    (hs : ∀ y ∈ T, ∃ x ∈ S, f x = y)
    (ha : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ H.Adj (f x) (f y)) :
    options G S = options H T := by
  induction hz : S.card using Nat.strong_induction_on generalizing S T with
  | h n ih =>
    have child (v : V) (hv : v ∈ S) :
        value G (move G S v) = value H (move H T (f v)) := by
      have mem (x : V) (hx : x ∈ S) : x ∈ move G S v ↔ f x ∈ move H T (f v) := by
        have eq : f x = f v ↔ x = v := ⟨hi x hx v hv, congrArg f⟩
        simp only [move, Finset.mem_filter, hx, hf x hx, true_and, ne_eq, eq, ha v hv x hx]
      rw [value_eq_mex, value_eq_mex H]
      apply congrArg mex
      refine ih _ (hz ▸ move_lt G S v hv) _ _ ?_ ?_ ?_ ?_ rfl
      · exact fun x hx => (mem x (move_sub G S v hx)).mp hx
      · exact fun x hx y hy => hi x (move_sub G S v hx) y (move_sub G S v hy)
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := hs y (move_sub H T (f v) hy)
        exact ⟨x, (mem x hx).mpr hy, rfl⟩
      · exact fun x hx y hy => ha x (move_sub G S v hx) y (move_sub G S v hy)
    ext k
    simp only [options, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, he⟩
      exact ⟨f v, hf v hv, (child v hv).symm.trans he⟩
    · rintro ⟨w, hw, he⟩
      obtain ⟨v, hv, rfl⟩ := hs w hw
      exact ⟨v, hv, (child v hv).trans he⟩

theorem value_iso (G : SimpleGraph V) (H : SimpleGraph W) (S : Finset V) (T : Finset W)
    (f : V → W) (hf : ∀ x ∈ S, f x ∈ T)
    (hi : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y)
    (hs : ∀ y ∈ T, ∃ x ∈ S, f x = y)
    (ha : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ H.Adj (f x) (f y)) :
    value G S = value H T := by
  rw [value_eq_mex, value_eq_mex H, options_iso G H S T f hf hi hs ha]

end Lax366914Proofs.SG
