import PAK.PostDrawChoice
import PAK.PostDrawIsolated
import PAK.CorridorDefs

/-! Embed all posts and their required edges in one expansion. Each
undirected source edge contributes a different tip for each of its ends. -/
namespace PAK.Geometry.Placement
open Lax366914 Geography
open Lax68.Planar
open scoped Classical

variable (D : Input) (f : Fin D.n → Fin D.n)

/-- Each non-isolated site uses one center and one tip. Isolated
sites use both ends of a reserved segment. -/
noncomputable def position : Post D.n → Hub (underlying D) ⊕ Post D.n
  | .inl i => if h : (underlying D).Adj i (f i) then
      .inl (if exitLone D i then .inl i else tip h) else .inr (.inl i)
  | .inr i => if h : (underlying D).Adj i (f i) then
      .inl (if exitLone D i then tip h else .inl i) else .inr (.inr i)

private def origin : Hub (underlying D) ⊕ Post D.n → Fin D.n
  | .inl (.inl i) => i
  | .inl (.inr e) => e.val.1
  | .inr (.inl i) => i
  | .inr (.inr i) => i

private theorem tip_input (i : Fin D.n) :
    origin (D := D) (position D f (.inl i)) = i ∧
    origin (D := D) (position D f (.inr i)) = i := by
  by_cases h₁ : (underlying D).Adj i (f i) <;>
      by_cases e : exitLone D i <;> simp [position,h₁,e,tip,origin]

theorem position_inj : Function.Injective (position D f) := by
  rintro (i|i) (j|j) h
  · exact congrArg _ (((tip_input D f i).1.symm.trans
      (congrArg (origin (D := D)) h)).trans (tip_input D f j).1)
  · have eq := ((tip_input D f i).1.symm.trans
      (congrArg (origin (D := D)) h)).trans (tip_input D f j).2
    subst j
    by_cases h₁ : (underlying D).Adj i (f i) <;>
      by_cases e : exitLone D i <;> simp [position,h₁,e,tip] at h
  · have eq := ((tip_input D f i).2.symm.trans
      (congrArg (origin (D := D)) h)).trans (tip_input D f j).1
    subst j
    by_cases h₁ : (underlying D).Adj i (f i) <;>
      by_cases e : exitLone D i <;> simp [position,h₁,e,tip] at h
  · exact congrArg _ (((tip_input D f i).2.symm.trans
      (congrArg (origin (D := D)) h)).trans (tip_input D f j).2)

local notation "E" => enlarged (underlying D) (mode D)

local notation "R" => reserve E D.n

private theorem use_left {x y : Hub (underlying D)} (h : (E).Adj x y) :
    (R).Adj (.inl x) (.inl y) := .inl ⟨x,y,h,rfl,rfl⟩

theorem base (i : Fin D.n) : (R).Adj (position D f (.inr i)) (position D f (.inl i)) := by
  by_cases h : (underlying D).Adj i (f i)
  · rw [position,position,dif_pos h,dif_pos h]
    apply use_left
    by_cases lone : exitLone D i
    · rw [if_pos lone,if_pos lone]
      exact ⟨by simp [tip],.inr (.own h)⟩
    · rw [if_neg lone,if_neg lone]
      exact ⟨by simp [tip],.inl (.own h)⟩
  · rw [position,position,dif_neg h,dif_neg h]
    exact .inr ⟨.inr i,.inl i,⟨by simp,.inr ⟨i,rfl,rfl⟩⟩,rfl,rfl⟩

variable {D f}

theorem route (hf : ∀ u, (∃ v, (underlying D).Adj u v) → (underlying D).Adj u (f u))
    (choice : ∀ u v, needed D u v → f u = v)
    {i j : Fin D.n} (e : (underlying D).Adj i j) (a : D.arc i j) :
    (R).Adj (position D f (.inr i)) (position D f (.inl j)) := by
  have hi' := hf i ⟨j,e⟩
  have hj' := hf j ⟨i,e.symm⟩
  have exit_eq (h : exitLone D i) : tip hi' = tip e := by
    apply tip_eq.mpr
    exact ⟨rfl, choice _ _ (by rw [needed, if_pos h]; exact a)⟩
  have entrance_eq (h : ¬ exitLone D j) : tip hj' = tip e.symm := by
    apply tip_eq.mpr
    exact ⟨rfl, choice _ _ (by rw [needed, if_neg h]; exact a)⟩
  rw [position,position,dif_pos hi',dif_pos hj']
  apply use_left
  by_cases hi : exitLone D i <;> by_cases hj : exitLone D j
  · rw [if_pos hi,if_pos hj,exit_eq hi]
    exact ⟨by simp [tip],.inr (.other e (by simp [mode,hi,hj]))⟩
  · rw [if_pos hi,if_neg hj,exit_eq hi,entrance_eq hj]
    exact ⟨fun eq => e.ne (tip_eq.mp eq).1,.inl (.across e (by simp [mode,hi,hj]))⟩
  · rw [if_neg hi,if_pos hj]
    exact ⟨fun eq => e.ne (Sum.inl.inj eq),.inl (.base e)⟩
  · rw [if_neg hi,if_neg hj,entrance_eq hj]
    exact ⟨by simp [tip],.inl (.other e.symm (by simp [mode,hi,hj]))⟩

theorem posts_of_expansion (hd : Subdivision.Degrees D) (hb : ∃ c, Bipartition D c)
    (hp : IsPlanar (enlarged (underlying D) (mode D))) : IsPlanar (postGraph D) := by
  obtain ⟨f,hf,choice⟩ := choose_tip hd hb
  obtain ⟨c,bip⟩ := hb
  have edge (i j) (t : i = j ∨ D.arc i j) :
      (R).Adj (position D f (.inr i)) (position D f (.inl j)) := by
    rcases t with rfl | a
    · exact base D f _
    · exact route hf choice ⟨fun eq => bip i j a (congrArg c eq),.inl a⟩ a
  apply planar_of_inclusion (reserve_planar D.n hp) (position D f) (position_inj D f)
  intro x y h
  rcases h.2 with ⟨i,j,rfl,rfl,t⟩ | ⟨i,j,rfl,rfl,t⟩
  · exact edge i j t
  · exact (edge i j t).symm

end PAK.Geometry.Placement
