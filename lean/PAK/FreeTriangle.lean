import Mathlib.Tactic.LinearCombination
import PAK.FreeDefs
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

namespace PAK.Geometry
open Lax68.StraightLineDrawings Filter Set Topology
noncomputable section

/-- Rotate the base vector by a quarter turn. -/
def normal (p q : Point) : Point := (-(q.2 - p.2), q.1 - p.1)

private def dot (u v : Point) := u.1 * v.1 + u.2 * v.2

private theorem along (p q : Point) : dot (q - p) (normal p q) = 0 := by
  simp only [dot, normal, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem same_length (p q : Point) : dot (normal p q) (normal p q) = dot (q-p) (q-p) := by
  simp only [dot, normal, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem length_pos {p q : Point} (hne : p ≠ q) : 0 < dot (q-p) (q-p) := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  by_cases a : q.1 = p.1
  · have b : q.2 ≠ p.2 := fun h => hne (Prod.ext a h).symm
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr (sub_ne_zero.mpr b))
  exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr (sub_ne_zero.mpr a)) (mul_self_nonneg _)

private theorem coords (p q d : Point) (ho : dot (q-p) d = 0)
    (he : dot d d = dot (q-p) (q-p)) (z : Point) (t : ℝ) :
    dot (q-p) (embed p q (t • d) z - p) = z.1 * dot (q-p) (q-p) ∧
    dot d (embed p q (t • d) z - p) = z.2 * t * dot (q-p) (q-p) := by
  simp only [dot, embed, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
  constructor
  · linear_combination z.2 * t * ho
  · linear_combination z.1 * ho + z.2 * t * he

private theorem embed_inj {p q : Point} (ne : p ≠ q) {t : ℝ} (ht : 0 < t) :
    Function.Injective (embed p q (t • normal p q)) := by
  intro z w e
  have cz := coords p q _ (along p q) (same_length p q) z t
  have cw := coords p q _ (along p q) (same_length p q) w t
  rw [e] at cz
  have len := (length_pos ne).ne'
  exact Prod.ext (mul_right_cancel₀ len (cz.1.symm.trans cw.1))
    (mul_right_cancel₀ ht.ne' (mul_right_cancel₀ len (cz.2.symm.trans cw.2)))

private theorem no_hit (p q n : Point) {K : Set Point} (cl : IsClosed K)
    (avoid : ∀ w ∈ segment ℝ p q, w ∉ K) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ z, InTriangle z → embed p q (t • n) z ∉ K := by
  let f := fun x : ℝ × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) =>
    embed p q (x.1 • n) (x.2.1.val, x.2.2.val)
  have cf : Continuous f := by unfold f embed; dsimp; fun_prop
  have bad : IsClosed (Prod.fst '' (f ⁻¹' K)) :=
    isClosedMap_fst_of_compactSpace _ (cl.preimage cf)
  have safe : (0 : ℝ) ∉ Prod.fst '' (f ⁻¹' K) := by
    rintro ⟨⟨t,x,y⟩, h, eq⟩
    change t = 0 at eq
    subst t
    apply avoid _ _ h
    rw [segment_eq_image']
    exact ⟨x.val,x.property,by simp [f,embed]⟩
  apply Filter.Eventually.mono (bad.isOpen_compl.eventually_mem safe)
  intro t ht z hz hit
  obtain ⟨a,b,c⟩ := hz
  have x : z.1 ∈ Icc (0:ℝ) 1 := ⟨a.trans b,by linarith⟩
  have y : z.2 ∈ Icc (0:ℝ) 1 := ⟨a,b.trans x.2⟩
  exact ht ⟨(t,⟨z.1,x⟩,⟨z.2,y⟩),hit,rfl⟩


/-- An edge leaving an anchor to either side of the base cannot enter a
sufficiently thin triangle. If its signed height is positive, take the
triangle slope below the slope of that edge. -/
private theorem from_anchor {p q d : Point} (ne : p ≠ q) (ho : dot (q-p) d = 0)
    (he : dot d d = dot (q-p) (q-p)) (r : Point) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z, InTriangle z →
      embed p q (t • d) z ∈ segment ℝ p r → z.2 = 0 := by
  let a := dot (q-p) (r-p)
  let b := dot d (r-p)
  have slope : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < b → t * a < b := by
    by_cases h : 0 < b
    · have cont : Continuous (fun t : ℝ => t * a) := by fun_prop
      have lo : (fun t : ℝ => t * a) 0 < b := by simpa using h
      exact eventually_nhdsWithin_of_eventually_nhds
        ((cont.continuousAt.eventually_lt_const lo).mono fun _ ht _ => ht)
    · exact Eventually.of_forall fun _ hb => (h hb).elim
  have positive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [positive, slope] with t ht hs
  intro z hz hz'
  by_contra h
  have hi := lt_of_le_of_ne hz.1 (Ne.symm h)
  rw [segment_eq_image'] at hz'
  obtain ⟨s,hs',eq⟩ := hz'
  obtain ⟨cx, cy⟩ := coords p q d ho he z t
  rw [← eq, add_sub_cancel_left] at cx cy
  have scale (v : Point) : dot v (s • (r-p)) = s * dot v (r-p) := by
    simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [scale] at cx cy
  have len := length_pos ne
  have pos : 0 < s * b := cy.symm ▸ mul_pos (mul_pos hi ht) len
  have hp : 0 < b := pos_of_mul_pos_right pos hs'.1
  have bound : s * b ≤ s * (t * a) := calc
    _ = z.2 * t * dot (q-p) (q-p) := cy
    _ ≤ z.1 * t * dot (q-p) (q-p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz.2.1 ht.le) len.le
    _ = t * (s * a) := by dsimp [a]; rw [cx]; ring
    _ = _ := by ring
  exact (not_lt_of_ge bound) (mul_lt_mul_of_pos_left (hs hp) (pos_of_mul_pos_left pos hp.le))

private theorem from_other {p q : Point} (ne : p ≠ q) (r : Point) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z, InTriangle z →
      embed p q (t • normal p q) z ∈ segment ℝ q r → z.2 = 0 := by
  have ho : dot (p-q) (normal p q) = 0 := by
    simp only [dot, normal, Prod.fst_sub, Prod.snd_sub]
    ring
  have he : dot (normal p q) (normal p q) = dot (p-q) (p-q) := by
    rw [same_length]
    simp only [dot, Prod.fst_sub, Prod.snd_sub]
    ring
  filter_upwards [from_anchor ne.symm ho he r] with t avoid
  intro z hz hit
  obtain ⟨a,b,c⟩ := hz
  have eq : embed q p (t • normal p q) (1-z.1,z.2) = embed p q (t • normal p q) z := by
    ext <;> simp [embed] <;> ring
  exact avoid (1-z.1,z.2) ⟨a, by dsimp; linarith, by dsimp; linarith⟩ (eq.symm ▸ hit)


section
variable {V : Type*} {G : SimpleGraph V} (f : StraightLineDrawing G) {a b : V}

private theorem avoid_vertex (e : G.Adj a b) (v : V) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z, InTriangle z →
      f.point v = embed (f.point a) (f.point b) (t • normal (f.point a) (f.point b)) z →
      v = a ∨ v = b := by
  by_cases h : v = a ∨ v = b
  · exact Eventually.of_forall fun _ _ _ _ => h
  have avoid : ∀ w ∈ segment ℝ (f.point a) (f.point b), w ∉ ({f.point v} : Set Point) := by
    rintro w hw (rfl : w = f.point v)
    exact f.noVertexOnEdge e (fun hv => h (.inl hv)) (fun hv => h (.inr hv)) hw
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (no_hit _ _ (normal (f.point a) (f.point b)) isClosed_singleton avoid)] with t ht
  intro z hz eq
  exact (ht z hz eq.symm).elim

private theorem avoid_edge (e : G.Adj a b) {u v : V} (uv : G.Adj u v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z, InTriangle z →
      embed (f.point a) (f.point b) (t • normal (f.point a) (f.point b)) z ∈
      segment ℝ (f.point u) (f.point v) → z.2 = 0 := by
  have ne : f.point a ≠ f.point b := f.injective.ne e.ne
  by_cases ua : u = a
  · subst u
    exact from_anchor ne (along _ _) (same_length _ _) _
  by_cases ub : u = b
  · subst u
    exact from_other ne _
  by_cases va : v = a
  · subst v
    rw [segment_symm]
    exact from_anchor ne (along _ _) (same_length _ _) _
  by_cases vb : v = b
  · subst v
    rw [segment_symm]
    exact from_other ne _
  have apart : Disjoint ({a,b} : Set V) ({u,v} : Set V) := by
    simp only [Set.disjoint_left,Set.mem_insert_iff,Set.mem_singleton_iff]
    grind
  have cl : IsClosed (segment ℝ (f.point u) (f.point v)) := by
    rw [segment_eq_image']
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (no_hit _ _ (normal (f.point a) (f.point b)) cl
      (fun _ h k => Set.disjoint_left.mp (f.disjointEdges e uv apart) h k))] with t ht
  intro z hz hit
  exact (ht z hz hit).elim

/-- Every sufficiently small positive multiple of the perpendicular
gives a free triangle. Its apex is the midpoint plus half that multiple. -/
theorem freeTriangle_eventually [Finite V] (e : G.Adj a b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, FreeTriangle f a b (t • normal (f.point a) (f.point b)) := by
  have vertices := eventually_all.mpr (avoid_vertex f e)
  have edges : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u v, G.Adj u v → ∀ z, InTriangle z →
      embed (f.point a) (f.point b) (t • normal (f.point a) (f.point b)) z ∈
      segment ℝ (f.point u) (f.point v) → z.2 = 0 := by
    apply eventually_all.mpr
    intro u
    apply eventually_all.mpr
    intro v
    exact eventually_all.mpr fun h => avoid_edge f e h
  have positive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [positive,vertices,edges] with t ht hv he
  exact ⟨embed_inj (f.injective.ne e.ne) ht, fun {v z} => hv v z,
    fun {u v z} hz uv => he u v uv z hz⟩

/-- Lemma F. A finite straight-line drawing admits a free triangle
on any chosen edge. -/
theorem freeTriangle [Finite V] (e : G.Adj a b) : ∃ d : Point, FreeTriangle f a b d := by
  obtain ⟨t,h⟩ := (freeTriangle_eventually f e).exists
  exact ⟨_,h⟩

end
end
end PAK.Geometry
