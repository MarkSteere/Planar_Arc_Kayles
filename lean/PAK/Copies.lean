import PAK.Data

/-! Copy numbers 0–23 are private entrances. Copies 24–31 are shared.
Copies 32–37 are the six private exits, in the order of the paper's J list. -/
namespace PAK.Data

def index (h : ℕ) (k : Fin 38) : ℕ :=
  if k.val < 24 then
    if k.val < 12 ∧ h = 8 then k.val / 3 + 4 else k.val / 3 + 8
  else if k.val < 32 then (k.val - 24) / 2
  else Exits.J h ⟨k.val - 32, by omega⟩

def copy (h : ℕ) (k : Fin 38) : Row := row h (index h k)

theorem valid_index {h : ℕ} (hh : h = 4 ∨ h = 8) (k : Fin 38) :
    index h k < 16 ∧ index h k / 4 ≠ h / 4 := by
  revert k
  rcases hh with rfl | rfl <;> decide +kernel

/-- The start omits the private entrance copies. -/
def copies (start : Bool) := (List.finRange 38).filter fun k =>
  !start || decide (24 ≤ k.val)

def vertices (h : ℕ) (start : Bool) : ℕ :=
  (if start then 1 else 2) + ((copies start).map fun k => (copy h k).n).sum

theorem sizes :
    vertices 4 true = 456 ∧ vertices 8 true = 447 ∧
    vertices 4 false = 937 ∧ vertices 8 false = 1066 := by decide +kernel

/-- The sum for the two choices of which side receives label 4. -/
theorem size_bound (p q : ℕ) (h : ℕ) (hh : h = 4 ∨ h = 8) :
    let left := vertices h true + p * vertices 4 false + q * vertices 8 false
    let right := vertices (12 ^^^ h) true + p * vertices 8 false + q * vertices 4 false
    min left right ≤ 2003 * (p + q + 1) / 2 - 550 := by
  obtain ⟨a,b,c,d⟩ := sizes
  dsimp only
  rcases hh with rfl | rfl
  · rw [show 12 ^^^ 4 = (8 : ℕ) by rfl, a, b, c, d]
    omega
  · rw [show 12 ^^^ 8 = (4 : ℕ) by rfl, a, b, c, d]
    omega

end PAK.Data
