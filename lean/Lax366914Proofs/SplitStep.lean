import Lax366914Proofs.DrawingProbe

/-! Drawing an additional vertex while keeping all earlier coordinates.
The contracted graph here has an injective map into the old graph. -/
namespace Lax366914Proofs.Geo

open SimpleGraph Lax68.StraightLineDrawings Lax68.Planar
open Lax366914Proofs.DrawingProbe
variable {V : Type*} {G H : SimpleGraph V} {x y : V}

private theorem collapse_adj [DecidableEq V] (hxy : x ≠ y)
    (hold : ∀ {a b}, H.Adj a b → a ≠ y → b ≠ y → G.Adj a b)
    (hnear : ∀ {a}, H.Adj y a → a ≠ x → G.Adj x a)
    {a b : {v : V // v ≠ y}} (he : (edgeContract H hxy).Adj a b) : G.Adj a.val b.val := by
  rcases he with ⟨hab,u,v,h,e,f⟩
  have hn : a.val ≠ b.val := fun eq => hab (Subtype.ext eq)
  rcases (contractMap_eq_iff hxy u a).mp e with hu | ⟨hu,ha⟩ <;>
    rcases (contractMap_eq_iff hxy v b).mp f with hv | ⟨hv,hb⟩ <;>
    rw [hu,hv] at h
  · exact hold h a.property b.property
  · rw [hb]
    exact (hnear h.symm (hb ▸ hn)).symm
  · rw [ha]
    exact hnear h (ha ▸ hn.symm)
  · exact (h.ne rfl).elim

/-- A sufficiently small positive displacement may also be required to land in
a prescribed open set containing the old point. The choice is local to this step. -/
theorem add_in [Finite V] [DecidableEq V] (D : StraightLineDrawing G)
    (hxy : x ≠ y) (hold : ∀ {a b}, H.Adj a b → a ≠ y → b ≠ y → G.Adj a b)
    (hnear : ∀ {a}, H.Adj y a → a ≠ x → G.Adj x a)
    {w : Point} (hw : SplitDirection H (fun a => if a = y then D.point x else D.point a) x y w)
    {U : Set Point} (hop : IsOpen U) (hu : D.point x ∈ U) :
    ∃ D' : StraightLineDrawing H, (∀ v, v ≠ y → D'.point v = D.point v) ∧
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ D'.point y = D.point x + t • w ∧ D'.point y ∈ U := by
  let f : edgeContract H hxy →g G :=
    ⟨Subtype.val,fun he => collapse_adj hxy hold hnear he⟩
  let E := drawing_pullback D f Subtype.val_injective
  have hp : E.point ∘ contractMap hxy = fun a => if a = y then D.point x else D.point a := by
    ext1 a
    change D.point (contractMap hxy a).val = _
    by_cases h : a = y <;> simp [contractMap,h]
  rw [← hp] at hw
  obtain ⟨ε,hε,hgood⟩ := vertex_split_small hxy E hw
  have hcont : Continuous (fun t : ℝ => D.point x + t • w) := by fun_prop
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (hop.preimage hcont) (0 : ℝ)
    (by simpa using hu)
  let t := min ε (min δ 1) / 2
  have hm : 0 < min ε (min δ 1) := lt_min hε (lt_min hδ zero_lt_one)
  have ht : 0 < t := half_pos hm
  obtain ⟨h₁,h₂,h₃⟩ : t < ε ∧ t < δ ∧ t < 1 := by
    simpa only [lt_min_iff] using (half_lt_self hm)
  let D' := separated_drawing (hgood t ht h₁)
  refine ⟨D',?_,t,ht,h₃,?_,?_⟩
  · intro a ha
    change splitPlacement (E.point ∘ contractMap hxy) y w t a = _
    rw [hp,splitPlacement_of_ne _ _ _ _ ha,if_neg ha]
  · change splitPlacement (E.point ∘ contractMap hxy) y w t y = _
    rw [hp,splitPlacement_self,if_pos rfl]
  · change splitPlacement (E.point ∘ contractMap hxy) y w t y ∈ U
    rw [hp,splitPlacement_self,if_pos rfl]
    exact hball (show t ∈ Metric.ball (0 : ℝ) δ by
      simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht] using h₂)

theorem insert_planar [Finite V] [DecidableEq V] (D : StraightLineDrawing G)
    (hxy : x ≠ y) (hold : ∀ {a b}, H.Adj a b → a ≠ y → b ≠ y → G.Adj a b)
    (hnear : ∀ {a}, H.Adj y a → a ≠ x → G.Adj x a)
    {w : Point} (hw : SplitDirection H (fun a => if a = y then D.point x else D.point a) x y w) :
    IsPlanar H := by
  obtain ⟨D',_⟩ := add_in D hxy hold hnear hw isOpen_univ (Set.mem_univ _)
  exact ⟨D'⟩

end Lax366914Proofs.Geo
