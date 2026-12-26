import PAK.Subdivide
import PAK.Corridor
import Lax68.Planar
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Straight-line drawings of directed arc subdivisions

The four-vertex insertion keeps the original edge available in case
the reverse arc remains. No additional hypothesis on indegrees is needed.
-/
namespace PAK.Subdivision
open Lax366914.Geography Lax68.Planar Lax68.StraightLineDrawings
open PAK.Geometry
open scoped Classical

private def corridorMap {n : ℕ} (u v : Fin n) : Fin 4 → Fin (n+2) :=
  ![old u, old v, a n, b n]

private theorem corridorInj {n : ℕ} {u v : Fin n} (hne : u ≠ v) :
    Function.Injective (corridorMap u v) := by
  intro x y eq
  fin_cases x <;> fin_cases y <;> first | rfl | simp [corridorMap,old,a,b,Fin.ext_iff] at eq
  all_goals omega

private theorem split_drawing_aux {D : Input} {u v : Fin D.n}
    (ne : u ≠ v) (e : D.arc u v) (f : StraightLineDrawing (underlying D))
    {H : SimpleGraph (Fin 4)} (g : StraightLineDrawing H)
    (h₁ : H.Adj 0 2) (h₂ : H.Adj 2 3) (h₃ : H.Adj 3 1)
    (l : g.point 0 = (0,0)) (r : g.point 1 = (1,0))
    (t : ∀ j : Fin 4, j ≠ 0 → j ≠ 1 →
      0 < (g.point j).2 ∧ (g.point j).2 ≤ (g.point j).1 ∧ (g.point j).1 + (g.point j).2 ≤ 1) :
    ∃ R : StraightLineDrawing (underlying (splitArc D u v)), ∀ i, R.point (old i) = f.point i := by
  have base : (underlying D).Adj u v := ⟨ne,.inl e⟩
  have oi : Function.Injective (@old D.n) := fun _ _ h => by simpa [old] using h
  refine insert_drawing f g base l r t old (corridorMap u v) oi (corridorInj ne) rfl rfl ?_ ?_ ?_
  · intro i j eq
    fin_cases j
    · exact .inl rfl
    · exact .inr rfl
    · simp [corridorMap,old,a,Fin.ext_iff] at eq
    · simp [corridorMap,old,b] at eq
  · intro x
    refine Fin.cases (.inr ⟨3,rfl⟩) (fun i => ?_) x
    exact Fin.cases (.inr ⟨2,rfl⟩) (fun j => .inl ⟨j,rfl⟩) i
  · have forward (x y : Fin (D.n+2)) (n : x ≠ y) (h : (splitArc D u v).arc x y) :
        (∃ i j, (underlying D).Adj i j ∧ old i = x ∧ old j = y) ∨
        (∃ i j, H.Adj i j ∧ corridorMap u v i = x ∧ corridorMap u v j = y) := by
      rcases h with ⟨i,j,hij,_,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl ⟨i,j,⟨fun h => n (congrArg old h),.inl hij⟩,rfl,rfl⟩
      · exact .inr ⟨0,2,h₁,rfl,rfl⟩
      · exact .inr ⟨2,3,h₂,rfl,rfl⟩
      · exact .inr ⟨3,1,h₃,rfl,rfl⟩
    rintro x y ⟨n,h|h⟩
    · exact forward x y n h
    · rcases forward y x n.symm h with ⟨i,j,adj,h₄,h₅⟩|⟨i,j,adj,h₄,h₅⟩
      · exact .inl ⟨j,i,adj.symm,h₅,h₄⟩
      · exact .inr ⟨j,i,adj.symm,h₅,h₄⟩


/-- Split one directed arc. Retaining the old base segment in the
template allows an opposite arc to be present. -/
theorem split_drawing {D : Input} {u v : Fin D.n}
    (ne : u ≠ v) (e : D.arc u v) (f : StraightLineDrawing (underlying D)) :
    ∃ R : StraightLineDrawing (underlying (splitArc D u v)), ∀ i, R.point (old i) = f.point i := by
  obtain ⟨g,l,r,t⟩ := corridor true
  exact split_drawing_aux ne e f g ⟨by decide, .inl (.left _)⟩ ⟨by decide, .inl .top⟩
    ⟨by decide, .inr (.right _)⟩ l r t

theorem splitArc_planar {D : Input} {u v : Fin D.n}
    (p : IsPlanar (underlying D)) (ne : u ≠ v) (e : D.arc u v) :
    IsPlanar (underlying (splitArc D u v)) := by
  obtain ⟨f⟩ := p
  obtain ⟨R,_⟩ := split_drawing ne e f
  exact ⟨R⟩

/-- Any list of distinct non-loop arcs can be subdivided. -/
theorem splitList_planar_of_ne (D : Input) (es : List (Edge D.n))
    (p : IsPlanar (underlying D)) (hn : es.Nodup)
    (he : ∀ e ∈ es, D.arc e.1 e.2 ∧ e.1 ≠ e.2) :
    IsPlanar (underlying (splitList D es)) := by
  induction D, es using splitList.induct with
  | case1 D => rwa [splitList]
  | case2 D e rest ih =>
    rw [List.map_subtype (g := Prod.map (@old D.n) (@old D.n)) (fun _ _ => rfl),
      List.unattach_attach] at ih
    obtain ⟨h,ne⟩ := he e (List.mem_cons_self ..)
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp hn
    have oi : Function.Injective (@old D.n) := fun _ _ h => by simpa [old] using h
    rw [splitList]
    refine ih (splitArc_planar p ne h) (nodup.map (oi.prodMap oi)) ?_
    intro j hj
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
    obtain ⟨arc,diff⟩ := he z (List.mem_cons_of_mem _ hz)
    refine ⟨.inl ⟨z.1,z.2,arc,?_,rfl,rfl⟩,fun eq => diff (oi eq)⟩
    exact fun eq => fresh ((Prod.ext eq.1 eq.2 : z = e) ▸ hz)

/-- Planarity under precisely the subdivision choices allowed by the
game-value theorem `PAK.Core.prepared`. -/
theorem splitList_planar (D : Input) (es : List (Edge D.n))
    (p : IsPlanar (underlying D)) (hc : ∃ c, Bipartition D c) (hn : es.Nodup)
    (he : ∀ e ∈ es, D.arc e.1 e.2 ∧ indegree D e.2 = 2) :
    IsPlanar (underlying (splitList D es)) := by
  obtain ⟨c,bip⟩ := hc
  apply splitList_planar_of_ne D es p hn
  intro e h
  have arc := (he e h).1
  exact ⟨arc, fun eq => bip e.1 e.2 arc (congrArg c eq)⟩

end PAK.Subdivision
