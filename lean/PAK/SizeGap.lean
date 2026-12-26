import PAK.BoardSize

/-! The two complementary colorings have a size gap of at least nine.
The start contributes a difference of nine and the other sites change
the difference by multiples of 129. -/
namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open scoped Classical
variable (D : Geography.Input) (c : Fin D.n → Bool)

/-- Count the ordinary sites of label eight as 129 additional vertices
each above the common baseline. -/
theorem size_by_label :
    Fintype.card ↥(live D c) =
      937 * (D.n - 1) + 129 * ((Finset.univ.erase D.start).filter fun i => c i = false).card +
      (if c D.start then 456 else 447) := by
  obtain ⟨a,b,d,e⟩ := sizes
  let s := Finset.univ.erase D.start
  let f (i : Fin D.n) := vertices (lab c i) (i == D.start)
  have start : f D.start = if c D.start then 456 else 447 := by
    cases h : c D.start <;> simp [f,lab,h,a,b]
  have other (i) (hi : i ∈ s) :
      f i = 937 + (if c i = false then 129 else 0) := by
    have ne := (Finset.mem_erase.mp hi).1
    cases h : c i <;> simp [f,lab,beq_eq_false_iff_ne.mpr ne,h,d,e]
  rw [board_size, ← Finset.sum_erase_add _ f (Finset.mem_univ D.start), start,
    Finset.sum_congr rfl other, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const]
  simp only [s, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  omega

theorem board_size_gap :
    Fintype.card ↥(live D c) + 9 ≤ Fintype.card ↥(live D (fun i => !(c i))) ∨
    Fintype.card ↥(live D (fun i => !(c i))) + 9 ≤ Fintype.card ↥(live D c) := by
  rw [size_by_label, size_by_label]
  cases c D.start <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
    if_true, if_false] <;> omega

/-- The smaller board beats the average by at least four and a half vertices. -/
theorem exists_smaller_board (hb : ∃ b, Geography.Bipartition D b) :
    ∃ b, Geography.Bipartition D b ∧ 2 * Fintype.card ↥(live D b) + 1109 ≤ 2003 * D.n := by
  obtain ⟨b,hb⟩ := hb
  have sum := board_size_pair D b
  have pos := D.start.isLt
  rcases board_size_gap D b with lo|lo
  · exact ⟨b,hb,by omega⟩
  · exact ⟨fun i => !(b i),fun i j hij => by simpa using hb i j hij,by omega⟩

end PAK.Core
