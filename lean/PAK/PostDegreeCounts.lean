import PAK.Copies
import Mathlib.Data.Fintype.Prod

/-! Count each physical spoke by its copy and row vertex. -/
namespace PAK.PostDegree
open PAK.Data

abbrev Mark := Fin 38 × Fin 43

def entrances (h : ℕ) : Finset Mark := Finset.univ.filter fun p =>
  p.1.val < 32 ∧ p.2.val = (copy h p.1).x

def exits (h : ℕ) : Finset Mark := Finset.univ.filter fun p =>
  (24 ≤ p.1.val ∧ p.1.val < 32 ∧ some p.2.val ∈ (copy h p.1).ys) ∨
   (32 ≤ p.1.val ∧ p.2.val = (copy h p.1).x)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem counts {h : ℕ} (hh : h = 4 ∨ h = 8) :
    (entrances h).card = 32 ∧ (exits h).card = 30 := by
  rcases hh with rfl|rfl <;> decide +kernel

end PAK.PostDegree
