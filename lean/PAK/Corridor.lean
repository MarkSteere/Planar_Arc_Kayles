import PAK.Insert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

/-!
# The two four-vertex corridor templates

Both drawings keep the original base. In the first, the new vertices
subdivide a second route along that base. In the second, each new vertex
meets both anchors. The drawings have different coordinates.
-/
namespace PAK.Geometry
open Lax68.StraightLineDrawings
noncomputable section

inductive Link : Bool → Fin 4 → Fin 4 → Prop
  | base (m : Bool) : Link m 0 1
  | left (m : Bool) : Link m 0 2
  | right (m : Bool) : Link m 1 3
  | top : Link true 2 3
  | altL : Link false 0 3
  | altR : Link false 1 2

def Corridor (m : Bool) : SimpleGraph (Fin 4) := SimpleGraph.fromRel (Link m)

private def pt (m : Bool) (i : Fin 4) : Point :=
  if i.val = 0 then (0,0)
  else if i.val = 1 then (1,0)
  else if m then (if i.val = 2 then (1/4,1/4) else (3/4,1/4))
  else if i.val = 2 then (1/2,1/2) else (1/2,1/4)

private theorem inj (m : Bool) : Function.Injective (pt m) := by
  intro i j
  fin_cases i <;> fin_cases j <;> cases m <;> norm_num [pt,Prod.mk.injEq]

set_option maxHeartbeats 1200000 in
private theorem noForeign {m : Bool} {i j k : Fin 4} (e : Link m i j) (ki : k ≠ i) (kj : k ≠ j) :
    pt m k ∉ segment ℝ (pt m i) (pt m j) := by
  rintro ⟨a,b,ha,hb,s,h⟩
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  clear h
  cases m <;> cases e <;> fin_cases k <;>
    first | exact ki rfl | exact kj rfl |
      (norm_num [pt, -mul_eq_zero] at x y <;> linarith)

set_option maxHeartbeats 1000000 in
private theorem apart {m : Bool} {i j k l : Fin 4} (e : Link m i j) (e' : Link m k l)
    (sep : Disjoint ({i,j} : Set (Fin 4)) ({k,l} : Set (Fin 4))) :
    Disjoint (segment ℝ (pt m i) (pt m j)) (segment ℝ (pt m k) (pt m l)) := by
  have ik : i ≠ k := fun h => Set.disjoint_left.mp sep
    (show i ∈ ({i,j} : Set (Fin 4)) by simp) (by simp [h])
  have il : i ≠ l := fun h => Set.disjoint_left.mp sep
    (show i ∈ ({i,j} : Set (Fin 4)) by simp) (by simp [h])
  have jk : j ≠ k := fun h => Set.disjoint_left.mp sep
    (show j ∈ ({i,j} : Set (Fin 4)) by simp) (by simp [h])
  have jl : j ≠ l := fun h => Set.disjoint_left.mp sep
    (show j ∈ ({i,j} : Set (Fin 4)) by simp) (by simp [h])
  apply Set.disjoint_left.mpr
  rintro w ⟨a,b,ha,hb,s,rfl⟩ ⟨c,d,hc,hd,t,h⟩
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  clear h sep
  cases m <;> cases e <;> cases e' <;>
    first | exact ik rfl | exact il rfl | exact jk rfl | exact jl rfl |
      (norm_num [pt, -mul_eq_zero] at x y; linarith)

private def corridorDrawing (m : Bool) : StraightLineDrawing (Corridor m) where
  point := pt m
  injective := inj m
  noVertexOnEdge := by
    intro i j k e ki kj
    rcases e.2 with h|h
    · exact noForeign h ki kj
    · rw [segment_symm]
      exact noForeign h kj ki
  disjointEdges := by
    intro i j k l e e' sep
    rcases e.2 with h|h <;> rcases e'.2 with h'|h'
    · exact apart h h' sep
    · rw [segment_symm ℝ (pt m k)]
      rw [Set.pair_comm k l] at sep
      exact apart h h' sep
    · rw [segment_symm ℝ (pt m i)]
      rw [Set.pair_comm i j] at sep
      exact apart h h' sep
    · rw [segment_symm ℝ (pt m i),segment_symm ℝ (pt m k)]
      rw [Set.pair_comm k l,Set.pair_comm i j] at sep
      exact apart h h' sep

theorem corridor (m : Bool) : ∃ E : StraightLineDrawing (Corridor m),
    E.point 0 = (0,0) ∧ E.point 1 = (1,0) ∧ ∀ v, v ≠ 0 → v ≠ 1 →
      0 < (E.point v).2 ∧ (E.point v).2 ≤ (E.point v).1 ∧ (E.point v).1 + (E.point v).2 ≤ 1 := by
  refine ⟨corridorDrawing m,?_,?_,?_⟩
  · cases m <;> rfl
  · cases m <;> rfl
  intro v h k
  fin_cases v <;> first | exact (h rfl).elim | exact (k rfl).elim |
    (cases m <;> norm_num [corridorDrawing,pt])

end
end PAK.Geometry
