import PAK.FreeDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The normalized site triangle and its affine placement along the base. -/
namespace PAK.Geometry
open Lax68.StraightLineDrawings

variable {V W : Type*} {G : SimpleGraph V} {S : SimpleGraph W}
  {D : StraightLineDrawing G} {a b : V} {d : Point}

theorem embed_left (p q d : Point) : embed p q d (0,0) = p := by simp [embed]

theorem embed_right (p q d : Point) : embed p q d (1,0) = q := by
  simp [embed]

private theorem embed_mix (p q d x y : Point) (u v : ℝ) (s : u + v = 1) :
    embed p q d (u • x + v • y) = u • embed p q d x + v • embed p q d y := by
  have e : v = 1-u := by linarith
  subst v
  ext <;> simp [embed] <;> ring

theorem embed_segment (p q d x y w : Point) :
    w ∈ segment ℝ (embed p q d x) (embed p q d y) ↔
    ∃ z ∈ segment ℝ x y, w = embed p q d z := by
  constructor
  · rintro ⟨u,v,hu,hv,s,rfl⟩
    exact ⟨_,⟨u,v,hu,hv,s,rfl⟩,(embed_mix p q d x y u v s).symm⟩
  · rintro ⟨z,⟨u,v,hu,hv,s,rfl⟩,rfl⟩
    exact ⟨u,v,hu,hv,s,(embed_mix p q d x y u v s).symm⟩

theorem InTriangle.between {x y z : Point} (hx : InTriangle x) (hy : InTriangle y)
    (hz : z ∈ segment ℝ x y) : InTriangle z := by
  obtain ⟨u,v,hu,hv,s,rfl⟩ := hz
  obtain ⟨x₀,x₁,x₂⟩ := hx
  obtain ⟨y₀,y₁,y₂⟩ := hy
  unfold InTriangle
  simp only [Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg hu x₀) (mul_nonneg hv y₀),
    add_le_add (mul_le_mul_of_nonneg_left x₁ hu) (mul_le_mul_of_nonneg_left y₁ hv), ?_⟩
  linarith only [s,mul_le_mul_of_nonneg_left x₂ hu,mul_le_mul_of_nonneg_left y₂ hv]

theorem base_case {x y z : Point} (hx : InTriangle x) (hy : InTriangle y)
    (hz : z ∈ segment ℝ x y) (low : z.2 = 0) : z = x ∨ z = y ∨ (x.2 = 0 ∧ y.2 = 0) := by
  by_cases xx : z = x
  · exact Or.inl xx
  by_cases yy : z = y
  · exact Or.inr (.inl yy)
  obtain ⟨u,v,hu,hv,_,rfl⟩ := mem_openSegment_of_ne_left_right (Ne.symm xx) (Ne.symm yy) hz
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at low
  refine .inr (.inr ⟨?_,?_⟩)
  · apply le_antisymm _ hx.1
    by_contra! h
    exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos hu h) (mul_nonneg hv.le hy.1))) low
  · apply le_antisymm _ hy.1
    by_contra! h
    exact (ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg hu.le hx.1) (mul_pos hv h))) low

/-- Transport a local drawing by the injective affine map of the free triangle. -/
noncomputable def FreeTriangle.place (F : FreeTriangle D a b d)
    (E : StraightLineDrawing S) : StraightLineDrawing S where
  point v := embed (D.point a) (D.point b) d (E.point v)
  injective := F.inj.comp E.injective
  noVertexOnEdge := by
    intro i j k edge left right hit
    obtain ⟨z,hz,e⟩ := (embed_segment ..).mp hit
    exact E.noVertexOnEdge edge left right ((F.inj e).symm ▸ hz)
  disjointEdges := by
    intro i j k l edge edge' sep
    apply Set.disjoint_left.mpr
    intro w u v
    obtain ⟨z,hz,ez⟩ := (embed_segment ..).mp u
    obtain ⟨t,ht,et⟩ := (embed_segment ..).mp v
    exact Set.disjoint_left.mp (E.disjointEdges edge edge' sep) hz
      ((F.inj (et.symm.trans ez)) ▸ ht)

end PAK.Geometry
