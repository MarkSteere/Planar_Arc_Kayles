import Lax68.StraightLineDrawings

/-!
# Joining drawings on a common set of vertices

The target can omit edges of either drawing. Thus an auxiliary edge
used to hold a site can be discarded after the insertion.
-/
namespace PAK.Geometry
open Lax68.StraightLineDrawings

variable {V W X : Type*} {G : SimpleGraph V} {S : SimpleGraph W} {H : SimpleGraph X}

theorem pullPair (f : V → X) {i j k l : V}
    (h : Disjoint ({f i, f j} : Set X) ({f k, f l} : Set X)) :
    Disjoint ({i,j} : Set V) ({k,l} : Set V) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  refine (Set.disjoint_left.mp h) (show f z ∈ ({f i, f j} : Set X) from ?_) ?_
  · rcases hz with rfl|h
    · simp
    · simp [Set.mem_singleton_iff.mp h]
  · rcases hz' with rfl|h
    · simp
    · simp [Set.mem_singleton_iff.mp h]

/-- A pair of drawings can be combined if their points agree exactly at the
identified vertices, the two kinds of vertex-edge tests hold, and any pair
of edges from different drawings with disjoint endpoints are disjoint. -/
theorem joinDrawings (D : StraightLineDrawing G) (E : StraightLineDrawing S)
    (f : V → X) (g : W → X) (fi : Function.Injective f) (gi : Function.Injective g)
    (cover : ∀ x, (∃ i, f i = x) ∨ (∃ j, g j = x))
    (edges : ∀ x y, H.Adj x y → (∃ i j, G.Adj i j ∧ f i = x ∧ f j = y) ∨
      (∃ i j, S.Adj i j ∧ g i = x ∧ g j = y))
    (agree : ∀ i j, f i = g j ↔ D.point i = E.point j)
    (old : ∀ i j w, G.Adj i j → g w ≠ f i → g w ≠ f j →
      E.point w ∉ segment ℝ (D.point i) (D.point j))
    (new : ∀ i j v, S.Adj i j → f v ≠ g i → f v ≠ g j →
      D.point v ∉ segment ℝ (E.point i) (E.point j))
    (apart : ∀ i j k l, G.Adj i j → S.Adj k l →
      Disjoint ({f i,f j} : Set X) ({g k,g l} : Set X) →
      Disjoint (segment ℝ (D.point i) (D.point j)) (segment ℝ (E.point k) (E.point l))) :
    ∃ R : StraightLineDrawing H, ∀ i, R.point (f i) = D.point i := by
  have existsPoint (x : X) : ∃ p : Point, (∀ i, f i = x → p = D.point i) ∧
      (∀ j, g j = x → p = E.point j) := by
    rcases cover x with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact ⟨D.point i,fun i' h => congrArg _ (fi h.symm),fun j h => (agree i j).mp h.symm⟩
    · exact ⟨E.point j,fun i h => ((agree i j).mp h).symm,fun j' h => congrArg _ (gi h.symm)⟩
  choose p hp using existsPoint
  have pf (i) : p (f i) = D.point i := (hp _).1 i rfl
  have pg (j) : p (g j) = E.point j := (hp _).2 j rfl
  refine ⟨⟨p,?_,?_,?_⟩,pf⟩
  · intro x y e
    rcases cover x with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
      rcases cover y with ⟨j,rfl⟩|⟨j,rfl⟩ <;> simp only [pf,pg] at e
    · exact congrArg f (D.injective e)
    · exact (agree _ _).mpr e
    · exact ((agree _ _).mpr e.symm).symm
    · exact congrArg g (E.injective e)
  · intro x y z e zx zy
    rcases edges x y e with ⟨i,j,h,rfl,rfl⟩|⟨i,j,h,rfl,rfl⟩ <;>
      rcases cover z with ⟨k,rfl⟩|⟨k,rfl⟩ <;> simp only [pf,pg]
    · exact D.noVertexOnEdge h (fun t => zx (congrArg f t)) (fun t => zy (congrArg f t))
    · exact old i j k h zx zy
    · exact new i j k h zx zy
    · exact E.noVertexOnEdge h (fun t => zx (congrArg g t)) (fun t => zy (congrArg g t))
  · intro x y z w e e' sep
    rcases edges x y e with ⟨i,j,h,rfl,rfl⟩|⟨i,j,h,rfl,rfl⟩ <;>
      rcases edges z w e' with ⟨k,l,h',rfl,rfl⟩|⟨k,l,h',rfl,rfl⟩ <;> simp only [pf,pg]
    · exact D.disjointEdges h h' (pullPair f sep)
    · exact apart i j k l h h' sep
    · exact (apart k l i j h' h sep.symm).symm
    · exact E.disjointEdges h h' (pullPair g sep)

end PAK.Geometry
