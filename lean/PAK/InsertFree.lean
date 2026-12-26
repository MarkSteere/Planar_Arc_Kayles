import PAK.InsertUnion
import PAK.InsertAffine

/-! Joining a local drawing to any closed free triangle on the specified edge. -/
namespace PAK.Geometry
open Lax68.StraightLineDrawings

variable {V W X : Type*} {G : SimpleGraph V} {S : SimpleGraph W} {H : SimpleGraph X}
  {D : StraightLineDrawing G} {a b : V} {d : Point}

private theorem not_hit {i j k l : X} (sep : Disjoint ({i,j} : Set X) ({k,l} : Set X)) :
    (k ≠ i ∧ k ≠ j) ∧ (l ≠ i ∧ l ≠ j) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> rintro rfl
  · exact Set.disjoint_left.mp sep (show k ∈ ({k,j} : Set X) by simp) (by simp)
  · exact Set.disjoint_left.mp sep (show k ∈ ({i,k} : Set X) by simp) (by simp)
  · exact Set.disjoint_left.mp sep (show l ∈ ({l,j} : Set X) by simp) (by simp)
  · exact Set.disjoint_left.mp sep (show l ∈ ({i,l} : Set X) by simp) (by simp)

theorem insert_free (F : FreeTriangle D a b d) (E : StraightLineDrawing S)
    {l r : W} (base : G.Adj a b) (left : E.point l = (0,0)) (right : E.point r = (1,0))
    (bounds : ∀ v, v ≠ l → v ≠ r →
      0 < (E.point v).2 ∧ (E.point v).2 ≤ (E.point v).1 ∧ (E.point v).1 + (E.point v).2 ≤ 1)
    (f : V → X) (g : W → X) (fi : Function.Injective f) (gi : Function.Injective g)
    (fa : f a = g l) (fb : f b = g r) (cap : ∀ i j, f i = g j → j = l ∨ j = r)
    (cover : ∀ x, (∃ i, f i = x) ∨ (∃ j, g j = x))
    (edges : ∀ x y, H.Adj x y → (∃ i j, G.Adj i j ∧ f i = x ∧ f j = y) ∨
      (∃ i j, S.Adj i j ∧ g i = x ∧ g j = y)) :
    ∃ R : StraightLineDrawing H, ∀ i, R.point (f i) = D.point i := by
  let P := F.place E
  have atL : P.point l = D.point a := by
    change embed _ _ d (E.point l) = _
    rw [left,embed_left]
  have atR : P.point r = D.point b := by
    change embed _ _ d (E.point r) = _
    rw [right,embed_right]
  have inside (j : W) : InTriangle (E.point j) := by
    by_cases h : j = l
    · simp [h,left,InTriangle]
    by_cases t : j = r
    · simp [t,right,InTriangle]
    exact ⟨(bounds j h t).1.le,(bounds j h t).2⟩
  have onBase (j : W) (low : (E.point j).2 = 0) : j = l ∨ j = r := by
    by_contra! h
    exact (bounds j h.1 h.2).1.ne' low
  have agree (i : V) (j : W) : f i = g j ↔ D.point i = P.point j := by
    constructor
    · intro h
      rcases cap i j h with rfl|rfl
      · rw [fi (h.trans fa.symm),atL]
      · rw [fi (h.trans fb.symm),atR]
    · intro h
      rcases F.vertex (inside j) h with rfl|rfl
      · exact fa.trans (congrArg g (P.injective (atL.trans h)))
      · exact fb.trans (congrArg g (P.injective (atR.trans h)))
  have old (i j : V) (w : W) (e : G.Adj i j) (hi : g w ≠ f i) (hj : g w ≠ f j) :
      P.point w ∉ segment ℝ (D.point i) (D.point j) := by
    intro hit
    rcases onBase w (F.edge (inside w) e hit) with rfl|rfl
    · rw [atL] at hit
      rw [← fa] at hi hj
      exact D.noVertexOnEdge e (fun h => hi (congrArg f h)) (fun h => hj (congrArg f h)) hit
    · rw [atR] at hit
      rw [← fb] at hi hj
      exact D.noVertexOnEdge e (fun h => hi (congrArg f h)) (fun h => hj (congrArg f h)) hit
  refine joinDrawings D P f g fi gi cover edges agree old ?_ ?_
  · intro i j v e hi hj hit
    obtain ⟨z,hz,eq⟩ := (embed_segment ..).mp hit
    rcases F.vertex ((inside i).between (inside j) hz) eq with rfl|rfl
    · rw [← atL] at hit
      rw [fa] at hi hj
      exact P.noVertexOnEdge e (fun h => hi (congrArg g h)) (fun h => hj (congrArg g h)) hit
    · rw [← atR] at hit
      rw [fb] at hi hj
      exact P.noVertexOnEdge e (fun h => hi (congrArg g h)) (fun h => hj (congrArg g h)) hit
  · intro i j k m edge twig sep
    obtain ⟨⟨ki,kj⟩,⟨mi,mj⟩⟩ := not_hit sep
    apply Set.disjoint_left.mpr
    intro w hw hnew
    obtain ⟨z,hz,rfl⟩ := (embed_segment ..).mp hnew
    have low := F.edge ((inside k).between (inside m) hz) edge hw
    rcases base_case (inside k) (inside m) hz low with rfl|rfl|⟨kl,ml⟩
    · exact old i j k edge ki kj hw
    · exact old i j m edge mi mj hw
    · have km := twig.ne
      rcases onBase k kl with rfl|rfl <;> rcases onBase m ml with rfl|rfl
      · exact km rfl
      · rw [← fa,← fb] at sep
        rw [atL,atR] at hnew
        exact Set.disjoint_left.mp (D.disjointEdges edge base (pullPair f sep)) hw hnew
      · rw [← fa,← fb] at sep
        rw [atL,atR] at hnew
        exact Set.disjoint_left.mp (D.disjointEdges edge base.symm (pullPair f sep)) hw hnew
      · exact km rfl

end PAK.Geometry
