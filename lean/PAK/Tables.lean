import PAK.R4_0
import PAK.R4_1
import PAK.R4_2
import PAK.R4_3
import PAK.R4_8
import PAK.R4_9
import PAK.R4_10
import PAK.R4_11
import PAK.R4_12
import PAK.R4_13
import PAK.R4_14
import PAK.R4_15
import PAK.R8_0
import PAK.R8_1
import PAK.R8_2
import PAK.R8_3
import PAK.R8_4
import PAK.R8_5
import PAK.R8_6
import PAK.R8_7
import PAK.R8_12
import PAK.R8_13
import PAK.R8_14
import PAK.R8_15
import PAK.Static
import Mathlib.Tactic.IntervalCases

/- Small, static checks of the partitions, marks and offsets on the exact rows.
Each larger scan is imported by its own module. -/
namespace PAK.Tree
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem R4_0.facts : Checked (row 4 0) R4_0.data 4 0 :=
  checked (by decide) (by decide) (by decide +kernel) R4_0.cells

theorem R4_1.facts : Checked (row 4 1) R4_1.data 4 1 :=
  checked (by decide) (by decide) (by decide +kernel) R4_1.cells

theorem R4_2.facts : Checked (row 4 2) R4_2.data 4 2 :=
  checked (by decide) (by decide) (by decide +kernel) R4_2.cells

theorem R4_3.facts : Checked (row 4 3) R4_3.data 4 3 :=
  checked (by decide) (by decide) (by decide +kernel) R4_3.cells

theorem R4_8.facts : Checked (row 4 8) R4_8.data 4 8 :=
  checked (by decide) (by decide) (by decide +kernel) R4_8.cells

theorem R4_9.facts : Checked (row 4 9) R4_9.data 4 9 :=
  checked (by decide) (by decide) (by decide +kernel) R4_9.cells

theorem R4_10.facts : Checked (row 4 10) R4_10.data 4 10 :=
  checked (by decide) (by decide) (by decide +kernel) R4_10.cells

theorem R4_11.facts : Checked (row 4 11) R4_11.data 4 11 :=
  checked (by decide) (by decide) (by decide +kernel) R4_11.cells

theorem R4_12.facts : Checked (row 4 12) R4_12.data 4 12 :=
  checked (by decide) (by decide) (by decide +kernel) R4_12.cells

theorem R4_13.facts : Checked (row 4 13) R4_13.data 4 13 :=
  checked (by decide) (by decide) (by decide +kernel) R4_13.cells

theorem R4_14.facts : Checked (row 4 14) R4_14.data 4 14 :=
  checked (by decide) (by decide) (by decide +kernel) R4_14.cells

theorem R4_15.facts : Checked (row 4 15) R4_15.data 4 15 :=
  checked (by decide) (by decide) (by decide +kernel) R4_15.cells

theorem R8_0.facts : Checked (row 8 0) R8_0.data 8 0 :=
  checked (by decide) (by decide) (by decide +kernel) R8_0.cells

theorem R8_1.facts : Checked (row 8 1) R8_1.data 8 1 :=
  checked (by decide) (by decide) (by decide +kernel) R8_1.cells

theorem R8_2.facts : Checked (row 8 2) R8_2.data 8 2 :=
  checked (by decide) (by decide) (by decide +kernel) R8_2.cells

theorem R8_3.facts : Checked (row 8 3) R8_3.data 8 3 :=
  checked (by decide) (by decide) (by decide +kernel) R8_3.cells

theorem R8_4.facts : Checked (row 8 4) R8_4.data 8 4 :=
  checked (by decide) (by decide) (by decide +kernel) R8_4.cells

theorem R8_5.facts : Checked (row 8 5) R8_5.data 8 5 :=
  checked (by decide) (by decide) (by decide +kernel) R8_5.cells

theorem R8_6.facts : Checked (row 8 6) R8_6.data 8 6 :=
  checked (by decide) (by decide) (by decide +kernel) R8_6.cells

theorem R8_7.facts : Checked (row 8 7) R8_7.data 8 7 :=
  checked (by decide) (by decide) (by decide +kernel) R8_7.cells

theorem R8_12.facts : Checked (row 8 12) R8_12.data 8 12 :=
  checked (by decide) (by decide) (by decide +kernel) R8_12.cells

theorem R8_13.facts : Checked (row 8 13) R8_13.data 8 13 :=
  checked (by decide) (by decide) (by decide +kernel) R8_13.cells

theorem R8_14.facts : Checked (row 8 14) R8_14.data 8 14 :=
  checked (by decide) (by decide) (by decide +kernel) R8_14.cells

theorem R8_15.facts : Checked (row 8 15) R8_15.data 8 15 :=
  checked (by decide) (by decide) (by decide +kernel) R8_15.cells


def data : ℕ → ℕ → Cert
  | 4, 0 => R4_0.data
  | 4, 1 => R4_1.data
  | 4, 2 => R4_2.data
  | 4, 3 => R4_3.data
  | 4, 8 => R4_8.data
  | 4, 9 => R4_9.data
  | 4, 10 => R4_10.data
  | 4, 11 => R4_11.data
  | 4, 12 => R4_12.data
  | 4, 13 => R4_13.data
  | 4, 14 => R4_14.data
  | 4, 15 => R4_15.data
  | 8, 0 => R8_0.data
  | 8, 1 => R8_1.data
  | 8, 2 => R8_2.data
  | 8, 3 => R8_3.data
  | 8, 4 => R8_4.data
  | 8, 5 => R8_5.data
  | 8, 6 => R8_6.data
  | 8, 7 => R8_7.data
  | 8, 12 => R8_12.data
  | 8, 13 => R8_13.data
  | 8, 14 => R8_14.data
  | 8, 15 => R8_15.data
  | _, _ => R4_0.data

theorem all_checked {h q : ℕ} (hh : h = 4 ∨ h = 8) (hq : q < 16 ∧ q / 4 ≠ h / 4) :
    Checked (row h q) (data h q) h q := by
  obtain ⟨upper,neq⟩ := hq
  rcases hh with rfl | rfl
  · interval_cases q
    · exact R4_0.facts
    · exact R4_1.facts
    · exact R4_2.facts
    · exact R4_3.facts
    · exact (neq (by decide)).elim
    · exact (neq (by decide)).elim
    · exact (neq (by decide)).elim
    · exact (neq (by decide)).elim
    · exact R4_8.facts
    · exact R4_9.facts
    · exact R4_10.facts
    · exact R4_11.facts
    · exact R4_12.facts
    · exact R4_13.facts
    · exact R4_14.facts
    · exact R4_15.facts
  · interval_cases q
    · exact R8_0.facts
    · exact R8_1.facts
    · exact R8_2.facts
    · exact R8_3.facts
    · exact R8_4.facts
    · exact R8_5.facts
    · exact R8_6.facts
    · exact R8_7.facts
    · exact (neq (by decide)).elim
    · exact (neq (by decide)).elim
    · exact (neq (by decide)).elim
    · exact (neq (by decide)).elim
    · exact R8_12.facts
    · exact R8_13.facts
    · exact R8_14.facts
    · exact R8_15.facts

end PAK.Tree
