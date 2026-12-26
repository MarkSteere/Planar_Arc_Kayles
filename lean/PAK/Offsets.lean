import Lax366914Proofs.SG

/-!
# XOR offsets for the core value

Planar Bipartite Arc Kayles, version 2.1.1, pages 6–8.
The four possible label totals and the elementary noncancellation argument
adapt the Planar Node Kayles module Lax366914Proofs.Bits (Apache 2.0).
-/

namespace PAK.Offsets

/-- The entrance-only charge H is an XOR of labels 4 and 8. -/
def High (h : ℕ) : Prop := h = 0 ∨ h = 4 ∨ h = 8 ∨ h = 12

theorem high_lt {h : ℕ} (hh : High h) : h < 16 := by
  unfold High at hh
  omega

theorem high_xor {h k : ℕ} (hh : High h) (hk : High k) : High (h ^^^ k) := by
  unfold High
  rcases hh with rfl | rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl | rfl <;> decide

/-- XOR by H preserves the order of two values in the same block of four. -/
theorem low_lt {t f h : ℕ} (hh : High h) (hf : f < 16) (ht : t < f)
    (hd : f ^^^ t < 4) : t ^^^ h < f ^^^ h := by
  have all : ∀ a b : Fin 16, a.val < b.val → b.val ^^^ a.val < 4 →
      a.val ^^^ h < b.val ^^^ h := by
    rcases hh with rfl | rfl | rfl | rfl <;> decide +kernel
  exact all ⟨t, ht.trans hf⟩ ⟨f, hf⟩ ht hd

/-- For a high offset the required entrance index is outside the label block. -/
theorem index {h d : ℕ} (hh : h = 4 ∨ h = 8) (hd : 4 ≤ d) (hu : d < 16) :
    h ^^^ d < 16 ∧ (h ^^^ d) / 4 ≠ h / 4 := by
  have all : ∀ a : Fin 16, 4 ≤ a.val →
      h ^^^ a.val < 16 ∧ (h ^^^ a.val) / 4 ≠ h / 4 := by
    rcases hh with rfl | rfl <;> decide +kernel
  exact all ⟨d, hu⟩ hd

/-- An external move into an entrance-only site toggles its label and
possibly the opposite label. Neither can be canceled by the low offset. -/
theorem into_entrance {h k l : ℕ} (hh : h = 4 ∨ h = 8)
    (hk : k = 0 ∨ k = 12 ^^^ h) (hl : l < 4) : h ^^^ k ^^^ l ≠ 0 := by
  have all : ∀ i : Fin 4, h ^^^ k ^^^ i.val ≠ 0 := by
    rcases hh with rfl | rfl <;> rcases hk with rfl | rfl <;> decide +kernel
  exact all ⟨l, hl⟩

/-- The ordinary forest offset of a spoke at an entrance-only site
cannot cancel the label if the two differ, including for a remnant. -/
theorem entrance_change {h q : ℕ} (hne : q ≠ h) : h ^^^ q ≠ 0 := by
  intro he
  apply hne
  calc
    q = h ^^^ (h ^^^ q) := (Nat.xor_xor_cancel_left _ _).symm
    _ = h := by rw [he, Nat.xor_zero]

/-- For an out-of-order move between two intact sites the required
exit reply lies outside both the low block and the new exit's label block. -/
theorem external_reply {h k l : ℕ} (hh : h = 4 ∨ h = 8)
    (hk : k = 12 ^^^ h) (hl : l < 4) :
    4 ≤ k ^^^ l ∧ k ^^^ l < 16 ∧ (k ^^^ l) / 4 ≠ h / 4 := by
  have all : ∀ i : Fin 4, 4 ≤ k ^^^ i.val ∧ k ^^^ i.val < 16 ∧
      (k ^^^ i.val) / 4 ≠ h / 4 := by
    subst k
    rcases hh with rfl | rfl <;> decide +kernel
  exact all ⟨l, hl⟩

end PAK.Offsets
