import PAK.Winner
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Data.Fin.VecNotation

/-! The exit and nine tree vertices of shared copy 30 form the ten-cycle
on page 9. The construction works at every site, including the start. -/
namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data SimpleGraph

namespace Ten

/-- The entry `none` denotes the exit post B. -/
private def tour (h : ℕ) : Fin 10 → Option (Fin 43) :=
  if h = 4 then
    ![none, some 28, some 27, some 26, some 25, some 24, some 30, some 31, some 32, some 33]
  else
    ![none, some 5, some 4, some 3, some 2, some 1, some 0, some 17, some 18, some 19]

private def existsAt (r : Row) : Option (Fin 43) → Bool
  | none => true
  | some v => decide (v.val < r.n)

private def arrow (r : Row) : Option (Fin 43) → Option (Fin 43) → Bool
  | none, some v => decide (some v.val ∈ r.ys)
  | some u, some v => decide (0 < v.val ∧ r.parent[v.val-1]? = some u.val)
  | _, _ => false

private theorem valid {h : ℕ} (hh : h = 4 ∨ h = 8) :
    (∀ x y, tour h x = tour h y → x = y) ∧
    (∀ x, existsAt (copy h 30) (tour h x) = true) ∧
    ∀ x y, (cycleGraph 10).Adj x y →
      arrow (copy h 30) (tour h x) (tour h y) = true ∨
      arrow (copy h 30) (tour h y) (tour h x) = true := by
  rcases hh with rfl | rfl <;> decide +kernel

variable {n : ℕ} (i : Fin n)

private def position : Option (Fin 43) → Vertex n
  | none => B i
  | some v => limb i 30 v

private theorem injective : Function.Injective (position i) := by
  intro x y
  cases x <;> cases y <;> simp [position, B, limb]

variable (D : Geography.Input) (c : Fin D.n → Bool) (j : Fin D.n)
local notation "r" => copy (lab c j) 30

private theorem member (x : Option (Fin 43)) (h : existsAt r x = true) :
    position j x ∈ live D c := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  cases x with
  | none => exact True.intro
  | some v => exact ⟨Or.inr (by decide),of_decide_eq_true h⟩

private theorem wire (x y : Option (Fin 43)) (h : arrow r x y = true) :
    Wire D c (position j x) (position j y) := by
  cases y with
  | none => cases x <;> contradiction
  | some v =>
    cases x with
    | none => exact .exit j 30 v (.inl ⟨by decide, by decide, of_decide_eq_true h⟩)
    | some u => exact .tree j 30 u v (by unfold Row.link; exact of_decide_eq_true h)

include j in
/-- Include the cycle as a subgraph of the actual board. -/
theorem contained : cycleGraph 10 ⊑ boardGraph D c := by
  obtain ⟨inj,mem,edges⟩ := valid (label_cases c j)
  let f (x : Fin 10) : ↥(live D c) :=
    ⟨position j (tour (lab c j) x), member D c j _ (mem x)⟩
  have fi : Function.Injective f :=
    fun _ _ e => inj _ _ (injective j (congrArg Subtype.val e))
  refine ⟨⟨⟨f,?_⟩,fi⟩⟩
  intro x y e
  refine ⟨fun h => e.ne (fi (Subtype.ext h)),?_⟩
  exact (edges x y e).imp (wire D c j _ _) (wire D c j _ _)

end Ten

variable (D : Geography.Input) (c : Fin D.n → Bool)

theorem board_ten_cycle : ∃ v, ∃ p : (boardGraph D c).Walk v v, p.IsCycle ∧ p.length = 10 :=
  (cycleGraph_isContained_iff (by decide : 2 < 10)).mp (Ten.contained D c D.start)

theorem board_egirth_le : (boardGraph D c).egirth ≤ 10 := by
  obtain ⟨_,p,h,e⟩ := board_ten_cycle D c
  simpa only [e, Nat.cast_ofNat] using egirth_le_length h

theorem board_cycle : ¬ (boardGraph D c).IsAcyclic := by
  obtain ⟨_,p,h,_⟩ := board_ten_cycle D c
  exact fun ac => ac p h

end PAK.Core
