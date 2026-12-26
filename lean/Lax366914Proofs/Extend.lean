import Lax366914Proofs.DrawingProbe
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

/-!
Deletion and addition of isolated vertices in a straight-line drawing.
-/
set_option autoImplicit false

namespace Lax366914Proofs.Geo

open Lax68.Planar Lax68.StraightLineDrawings Lax366914Proofs.DrawingProbe

variable {V : Type*} {G H : SimpleGraph V}

/-- Forget vertices and edges by an injective homomorphism. -/
theorem pull {U : Type*} {J : SimpleGraph U} (hG : IsPlanar G)
    (f : U → V) (inj : Function.Injective f)
    (h : ∀ {a b}, J.Adj a b → G.Adj (f a) (f b)) : IsPlanar J := by
  obtain ⟨D⟩ := hG
  exact ⟨drawing_pullback D (G := J) ⟨f,fun {_ _} h' => h h'⟩ inj⟩

/-- Deleting edges needs no change of vertex coordinates. -/
theorem mono (hG : IsPlanar G) (h : H ≤ G) : IsPlanar H :=
  pull hG id Function.injective_id (fun {_ _} ha => h ha)

/-- The x-coordinate of a point on a segment is bounded by any upper
bound for the x-coordinates of the endpoints. -/
private lemma segment_bound {p q r : Point} {M : ℝ}
    (hp : p.1 ≤ M) (hq : q.1 ≤ M) (hr : r ∈ segment ℝ p q) : r.1 ≤ M := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hr
  change a * p.1 + b * q.1 ≤ M
  calc
    _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left hp ha)
      (mul_le_mul_of_nonneg_left hq hb)
    _ = M := by rw [← add_mul, hab, one_mul]

/-- Embed an old vertex set into a larger one. The spare labels are isolated,
so put them at distinct heights on a vertical line strictly to the right
of the entire old drawing. The old vertex set may be empty. -/
theorem extend [Finite V] {U : Type*} [Finite U] {J : SimpleGraph U}
    (hG : IsPlanar G) (f : V → U) (inj : Function.Injective f)
    (h : ∀ {a b}, J.Adj a b → ∃ u v, G.Adj u v ∧ f u = a ∧ f v = b) : IsPlanar J := by
  classical
  obtain ⟨D⟩ := hG
  obtain ⟨M,hM⟩ := (Set.finite_range (fun v => (D.point v).1)).bddAbove
  have bound (v : V) : (D.point v).1 ≤ M := hM ⟨v,rfl⟩
  let _ := Fintype.ofFinite U
  let e := Fintype.equivFin U
  let p : U → Point := fun u =>
    if hu : u ∈ Set.range f then D.point (Classical.choose hu)
    else (M + 1, ((e u).val : ℝ))
  have old (v : V) : p (f v) = D.point v := by
    have hv : f v ∈ Set.range f := ⟨v,rfl⟩
    unfold p
    rw [dif_pos hv, inj (Classical.choose_spec hv)]
  have far (a : U) (ha : a ∉ Set.range f) : p a = (M+1,((e a).val : ℝ)) := by
    exact dif_neg ha
  have apart (v : V) (a : U) (ha : a ∉ Set.range f) : p (f v) ≠ p a := by
    intro he
    rw [old,far a ha] at he
    have hf : (D.point v).1 = M+1 := congrArg Prod.fst he
    linarith [bound v]
  refine ⟨⟨p,?_,?_,?_⟩⟩
  · intro a b he
    by_cases ha : a ∈ Set.range f
    · obtain ⟨v,rfl⟩ := ha
      by_cases hb : b ∈ Set.range f
      · obtain ⟨w,rfl⟩ := hb
        rw [old,old] at he
        exact congrArg f (D.injective he)
      · exact (apart v b hb he).elim
    · by_cases hb : b ∈ Set.range f
      · obtain ⟨w,rfl⟩ := hb
        exact (apart w a ha he.symm).elim
      · rw [far a ha,far b hb] at he
        have hh : ((e a).val : ℝ) = ((e b).val : ℝ) := congrArg Prod.snd he
        exact e.injective (Fin.ext (Nat.cast_injective hh))
  · intro a b c hab hca hcb
    obtain ⟨u,v,huv,rfl,rfl⟩ := h hab
    rw [old,old]
    by_cases hc : c ∈ Set.range f
    · obtain ⟨w,rfl⟩ := hc
      rw [old]
      exact D.noVertexOnEdge huv (fun hh => hca (congrArg f hh))
        (fun hh => hcb (congrArg f hh))
    · intro hm
      have hle := segment_bound (bound u) (bound v) hm
      rw [far c hc] at hle
      exact (lt_add_one M).not_ge hle
  · intro a b c d hab hcd hdis
    obtain ⟨u,v,huv,rfl,rfl⟩ := h hab
    obtain ⟨w,z,hwz,rfl,rfl⟩ := h hcd
    rw [old,old,old,old]
    apply D.disjointEdges huv hwz
    simpa [Set.disjoint_left,inj.eq_iff] using hdis

end Lax366914Proofs.Geo
