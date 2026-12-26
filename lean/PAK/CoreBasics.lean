import PAK.Regular
import PAK.TreeLemma

/-! Initial regularity, uniqueness, classification and intact entrance copies. -/
namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open scoped Classical

variable (D : Geography.Input) (c : Fin D.n → Bool) (hc : Geography.Bipartition D c)

/-- Every copy begins full except for the omitted private entrance copies
at the start. The padding slots never belong to the slice. -/
theorem slice_live (i : Fin D.n) (k : Fin 38) :
    slice (live D c) i k =
    if i ≠ D.start ∨ 24 ≤ k.val then Tree.full (copy (lab c i) k) else ∅ := by
  have hh := label_cases c i
  have hn : (copy (lab c i) k).n ≤ 43 := (row_spec hh (valid_index hh k)).1
  ext v
  simp only [slice, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    live, limb, present]
  split
  next h =>
    rw [Tree.full, Finset.mem_range]
    constructor
    · rintro ⟨w, ⟨_, hw⟩, rfl⟩
      exact hw
    · intro hv
      exact ⟨⟨v, lt_of_lt_of_le hv hn⟩, ⟨h, hv⟩, rfl⟩
  next h => simp [h]

theorem initial : Goal.initial D c hc := by
  refine ⟨Finset.Subset.refl _, initial_unique D c hc, ?_⟩
  intro i
  have hb : B i ∈ live D c := by simp [live, present, B]
  have ha : A i ∈ live D c ↔ i ≠ D.start := by simp [live, present, A]
  simp only [site, hb, ha, if_true]
  split
  next h => intro k; simp [intact, slice_live, h]
  next h =>
    intro k
    split <;> simp_all only [intact, slice_live, false_or, if_true, if_false]

theorem unique : Goal.unique D c hc := fun r => r.2.1

theorem classify : Goal.classify D c hc :=
  fun _ he => Construction.classify D c hc he

/-- Every permitted index has at least two distinct copies incident to
the entrance. The last six slots, private to the exit, are excluded. -/
theorem two_copies {h q : ℕ} (hh : h = 4 ∨ h = 8) (hq : q < 16) (hb : q / 4 ≠ h / 4) :
    ∃ k l : Fin 38, k.val < 32 ∧ l.val < 32 ∧ k ≠ l ∧ index h k = q ∧ index h l = q := by
  have all : ∀ s : Fin 16, s.val / 4 ≠ h / 4 →
      ∃ t : Fin 31, index h (t.castLE (by decide)) = s.val ∧
        index h (t.succ.castLE (by decide)) = s.val := by
    rcases hh with rfl | rfl <;> decide +kernel
  obtain ⟨t, hk, hl⟩ := all ⟨q, hq⟩ hb
  exact ⟨t.castLE (by decide), t.succ.castLE (by decide),
    Nat.lt_succ_of_lt t.isLt, Nat.succ_lt_succ t.isLt, by simp [Fin.ext_iff], hk, hl⟩

/-- The one-exception rule leaves an intact copy for each permitted index,
even when every index has a damaged or missing copy. -/
theorem intact_supply {D : Geography.Input} {c : Fin D.n → Bool}
    {hc : Geography.Bipartition D c} {S : Finset (Vertex D.n)}
    (r : regular D c hc S) {i : Fin D.n} (a : A i ∈ S) (b : B i ∉ S)
    {q : ℕ} (hq : q < 16) (hblock : q / 4 ≠ lab c i / 4) :
    ∃ k : Fin 38, k.val < 32 ∧ index (lab c i) k = q ∧ intact c S i k := by
  have only := r.2.2 i
  rw [site, if_pos a, if_neg b] at only
  obtain ⟨k, l, ek, el, ne, hk, hl⟩ := two_copies (label_cases c i) hq hblock
  by_cases ok : intact c S i k
  · exact ⟨k, ek, hk, ok⟩
  · refine ⟨l, el, hl, ?_⟩
    by_contra bad
    exact ne (only.2.2 k l ⟨ek, ok⟩ ⟨el, bad⟩ (hk.trans hl.symm))

end PAK.Core
