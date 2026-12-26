import Lax366914.Planarity
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FunProp

/- SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0. See LICENSE and THIRD_PARTY.md.
Adapted from Clemens Kuske, Direct proofs for planar graph classes, Lax 303502,
commit 933c977cb4da25cafb15ec6c36e7217f27f80a05, Apache License 2.0.
Changes: selected and combined seven excerpts,
adjusted imports and namespace. Original geometric credits follow below. -/

set_option autoImplicit false

/- From PlaneCells.lean -/
namespace Lax366914Proofs.DrawingProbe
namespace SP

abbrev Point := ℝ × ℝ

def mix (u : ℝ) (p q : Point) : Point :=
  ((1-u)*p.1+u*q.1, (1-u)*p.2+u*q.2)
@[simp] theorem mix_one (p q : Point) : mix 1 p q = q := by simp [mix]
theorem segment_mix {p q z : Point} (h : z ∈ segment ℝ p q) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ mix u p q = z := by
  obtain ⟨a,b,ha,hb,hab,h⟩ := h
  refine ⟨b,hb,by linarith,?_⟩
  have he : a = 1-b := by linarith
  subst a
  exact h
end SP
end Lax366914Proofs.DrawingProbe


/- From EdgeContraction.lean -/
namespace Lax366914Proofs.DrawingProbe

open SimpleGraph

/-- Identify `y` with `x`, keeping the other vertex labels. -/
def contractMap {V : Type*} [DecidableEq V] {x y : V} (h : x ≠ y) : V → {v : V // v ≠ y} :=
  fun v => if hv : v = y then ⟨x,h⟩ else ⟨v,hv⟩

@[simp] theorem contractMap_right {V : Type*} [DecidableEq V] {x y : V}
    (h : x ≠ y) : contractMap h y = ⟨x,h⟩ := by simp [contractMap]

theorem contractMap_eq_iff {V : Type*} [DecidableEq V] {x y : V} (h : x ≠ y)
    (u : V) (v : {v : V // v ≠ y}) :
    contractMap h u = v ↔ u = v.val ∨ u = y ∧ v.val = x := by
  by_cases hu : u = y
  · subst u
    simp [contractMap,Subtype.ext_iff,Ne.symm v.property,eq_comm]
  · simp [contractMap,hu,Subtype.ext_iff]

/-- The simple graph obtained by contracting one edge, with loops suppressed. -/
def edgeContract {V : Type*} [DecidableEq V] (G : SimpleGraph V) {x y : V}
    (h : x ≠ y) : SimpleGraph {v : V // v ≠ y} := G.map (contractMap h)
end Lax366914Proofs.DrawingProbe


/- From SmallPlanar.lean -/
namespace Lax366914Proofs.DrawingProbe

open SimpleGraph Lax68.StraightLineDrawings
/-- Pull a drawing back along an injective graph homomorphism. -/
def drawing_pullback {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (D : StraightLineDrawing H) (f : G →g H) (hf : Function.Injective f) :
    StraightLineDrawing G where
  point := D.point ∘ f
  injective := D.injective.comp hf
  noVertexOnEdge hab hca hcb :=
    D.noVertexOnEdge (f.map_rel hab) (hf.ne hca) (hf.ne hcb)
  disjointEdges hab hcd hdis := by
    apply D.disjointEdges (f.map_rel hab) (f.map_rel hcd)
    simpa only [Set.image_insert_eq,Set.image_singleton] using
      Set.disjoint_image_of_injective hf hdis
end Lax366914Proofs.DrawingProbe


/- From DrawingStability.lean -/
namespace Lax366914Proofs.DrawingProbe

open SimpleGraph Lax68.StraightLineDrawings Set Topology

/-- Edges and singleton vertices, including isolated vertices. -/
def DrawingCell {V : Type*} (G : SimpleGraph V) (a b : V) : Prop := a = b ∨ G.Adj a b

/-- All disjoint cells have disjoint geometric realizations. -/
def SeparatedPlacement {V : Type*} (G : SimpleGraph V) (p : V → Point) : Prop :=
  ∀ a b c d, DrawingCell G a b → DrawingCell G c d →
    Disjoint ({a,b} : Set V) ({c,d} : Set V) →
    Disjoint (segment ℝ (p a) (p b)) (segment ℝ (p c) (p d))

theorem drawing_separated {V : Type*} {G : SimpleGraph V} (D : StraightLineDrawing G) :
    SeparatedPlacement G D.point := by
  intro a b c d hab hcd hdis
  have hn : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    simpa [Set.disjoint_left,and_assoc] using hdis
  rcases hab with rfl | hab <;> rcases hcd with rfl | hcd
  · simpa using D.injective.ne hn.1
  · simpa only [segment_same,Set.disjoint_singleton_left] using
      D.noVertexOnEdge hcd hn.1 hn.2.1
  · simpa only [segment_same,Set.disjoint_singleton_right] using
      D.noVertexOnEdge hab (Ne.symm hn.1) (Ne.symm hn.2.2.1)
  · exact D.disjointEdges hab hcd hdis

def separated_drawing {V : Type*} {G : SimpleGraph V} {p : V → Point}
    (h : SeparatedPlacement G p) : StraightLineDrawing G where
  point := p
  injective := by
    intro a b hab
    by_contra hn
    have hd := h a a b b (Or.inl rfl) (Or.inl rfl) (by simpa using hn)
    simp [hab] at hd
  noVertexOnEdge := by
    intro a b c hab hca hcb
    have hd := h c c a b (Or.inl rfl) (Or.inr hab) (by simp [hca,hcb])
    simpa only [segment_same,Set.disjoint_singleton_left] using hd
  disjointEdges hab hcd hdis := h _ _ _ _ (Or.inr hab) (Or.inr hcd) hdis

private theorem mem_segment_mix {p q z : Point} :
    z ∈ segment ℝ p q ↔ ∃ t : unitInterval, SP.mix t p q = z := by
  constructor
  · intro hz
    obtain ⟨t,ht,ht',he⟩ := SP.segment_mix hz
    exact ⟨⟨t,ht,ht'⟩,he⟩
  · rintro ⟨t,rfl⟩
    exact ⟨1-t,t,by have := t.property.2; linarith,t.property.1,by ring,rfl⟩

/-- Intersection of two closed segments is a closed condition on their four
endpoints. Compactness of the two interpolation parameters is essential. -/
theorem isClosed_segment_intersection {V : Type*} (a b c d : V) :
    IsClosed {p : V → Point | ¬Disjoint (segment ℝ (p a) (p b)) (segment ℝ (p c) (p d))} := by
  let Z : Set ((V → Point) × (unitInterval × unitInterval)) :=
    {z | SP.mix z.2.1 (z.1 a) (z.1 b) = SP.mix z.2.2 (z.1 c) (z.1 d)}
  have hZ : IsClosed Z := by
    apply isClosed_eq
    · dsimp [SP.mix]; fun_prop
    · dsimp [SP.mix]; fun_prop
  have hclosed := isClosedMap_fst_of_compactSpace Z hZ
  have heq : Prod.fst '' Z = {p : V → Point |
      ¬Disjoint (segment ℝ (p a) (p b)) (segment ℝ (p c) (p d))} := by
    ext p
    constructor
    · rintro ⟨⟨q,s,t⟩,h,rfl⟩ hd
      have hs : SP.mix s (q a) (q b) ∈ segment ℝ (q a) (q b) := mem_segment_mix.mpr ⟨s,rfl⟩
      have ht : SP.mix s (q a) (q b) ∈ segment ℝ (q c) (q d) := mem_segment_mix.mpr ⟨t,h.symm⟩
      exact Set.disjoint_left.mp hd hs ht
    · intro h
      obtain ⟨z,hz,hz'⟩ := Set.not_disjoint_iff.mp h
      obtain ⟨s,hs⟩ := mem_segment_mix.mp hz
      obtain ⟨t,ht⟩ := mem_segment_mix.mp hz'
      exact ⟨(p,s,t),hs.trans ht.symm,rfl⟩
  exact heq ▸ hclosed

end Lax366914Proofs.DrawingProbe


/- From VertexSplit.lean -/
/-!
The local geometric step in Diestel's contraction proof (Chapter 4,
Lemma 4.4.3 and Exercise 19), isolated from the remaining face and cyclic-order
arguments. Kaiser's Lecture 3, page 4, describes placing the second vertex
close to the contracted vertex in the appropriate sector.

Here the sector is supplied by explicit linear inequalities, one separating
functional per disjoint pair of incident cells. The conclusion is the exact
Lax68 straight-line drawing certificate. This module does not yet derive
the inequalities from a facial order or assert preservation of convex faces.
The geometric ray-order and polygon-boundary steps are developed in
`CyclicVertexSplit` and `ConvexVertexSplit`.
-/

set_option autoImplicit false

namespace Lax366914Proofs.DrawingProbe

open SimpleGraph Lax68.StraightLineDrawings Set Topology Filter

/-- A linear functional evaluated on a segment, relative to an origin. -/
private theorem linear_mix_sub (f : Point →ₗ[ℝ] ℝ) (o a b : Point) (s : ℝ) :
    f (SP.mix s a b - o) = (1-s) * f (a-o) + s * f (b-o) := by
  change f ((1-s) • a + s • b - o) = _
  simp only [map_sub, map_add, map_smul, smul_eq_mul]
  ring

/-- Moving the first endpoint strictly into a separating half-plane keeps
the new segment away from the old one. The second endpoint may lie on the
separating line, provided it is not on the old segment. -/
theorem disjoint_segment_shift {o a b w : Point} (f : Point →ₗ[ℝ] ℝ)
    (ha : f (a-o) ≤ 0) (hb : 0 ≤ f (b-o)) (hw : 0 < f w)
    (havoid : b ∉ segment ℝ o a) {t : ℝ} (ht : 0 < t) :
    Disjoint (segment ℝ o a) (segment ℝ (o + t • w) b) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨s,hs,hs',he⟩ := SP.segment_mix hz
  obtain ⟨r,hr,hr',he'⟩ := SP.segment_mix hz'
  have hleft : f (z-o) ≤ 0 := by
    rw [← he,linear_mix_sub]
    simpa using mul_nonpos_of_nonneg_of_nonpos hs ha
  have hright : f (z-o) = (1-r) * (t * f w) + r * f (b-o) := by
    rw [← he',linear_mix_sub]
    simp
  have hrb := mul_nonneg hr hb
  have hpos : 0 < t * f w := mul_pos ht hw
  have hr1 : r = 1 := by nlinarith
  rw [hr1,SP.mix_one] at he'
  exact havoid (he' ▸ hz)

/-- Move only the vertex `y`, by `t` times a chosen vector. -/
def splitPlacement {V : Type*} [DecidableEq V] (p : V → Point)
    (y : V) (w : Point) (t : ℝ) (v : V) : Point :=
  p v + if v = y then t • w else 0

@[simp] theorem splitPlacement_zero {V : Type*} [DecidableEq V]
    (p : V → Point) (y : V) (w : Point) : splitPlacement p y w 0 = p := by
  funext v
  simp [splitPlacement]

@[simp] theorem splitPlacement_self {V : Type*} [DecidableEq V]
    (p : V → Point) (y : V) (w : Point) (t : ℝ) :
    splitPlacement p y w t y = p y + t • w := by simp [splitPlacement]

theorem splitPlacement_of_ne {V : Type*} [DecidableEq V]
    (p : V → Point) (y : V) (w : Point) (t : ℝ) {v : V} (hv : v ≠ y) :
    splitPlacement p y w t v = p v := by simp [splitPlacement,hv]

theorem continuous_splitPlacement {V : Type*} [DecidableEq V]
    (p : V → Point) (y : V) (w : Point) : Continuous (splitPlacement p y w) := by
  apply continuous_pi
  intro v
  dsimp [splitPlacement]
  split_ifs <;> fun_prop

/-- A local half-plane certificate for splitting the coincident vertices
`x` and `y`. Each disjoint pair of incident cells may use its own separating
line; a single line separating all neighbours is not required. -/
def SplitDirection {V : Type*} (G : SimpleGraph V) (p : V → Point)
    (x y : V) (w : Point) : Prop :=
  ∀ a b, DrawingCell G x a → DrawingCell G y b → a ≠ y → b ≠ x → a ≠ b →
    ∃ f : Point →ₗ[ℝ] ℝ,
      f (p a-p x) ≤ 0 ∧ 0 ≤ f (p b-p x) ∧ 0 < f w

private theorem drawingCell_map {V W : Type*} {G : SimpleGraph V}
    (q : V → W) {a b : V} (h : DrawingCell G a b) :
    DrawingCell (G.map q) (q a) (q b) := by
  rcases h with rfl | hab
  · exact Or.inl rfl
  · by_cases he : q a = q b
    · exact Or.inl he
    · exact Or.inr (G.map_adj_apply' hab he)

private theorem contractMap_collision {V : Type*} [DecidableEq V]
    {x y a b : V} (hxy : x ≠ y) (hab : a ≠ b)
    (he : contractMap hxy a = contractMap hxy b) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  by_cases hay : a = y
  · subst a
    have hb := (contractMap_eq_iff hxy b ⟨x,hxy⟩).mp (by simpa using he.symm)
    rcases hb with hb | ⟨hb,_⟩
    · exact Or.inr ⟨rfl,hb⟩
    · exact (hab hb.symm).elim
  · by_cases hby : b = y
    · subst b
      have ha := (contractMap_eq_iff hxy a ⟨x,hxy⟩).mp (by simpa using he)
      rcases ha with ha | ⟨ha,_⟩
      · exact Or.inl ⟨ha,rfl⟩
      · exact (hay ha).elim
    · have he' : a = b := by simpa [contractMap,hay,hby,Subtype.ext_iff] using he
      exact (hab he').elim

/-- The two stars are separated for every positive displacement satisfying
the half-plane certificate. All other edge pairs are handled by stability. -/
theorem split_incident_cells {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hxy : x ≠ y) (D : StraightLineDrawing (edgeContract G hxy))
    {w : Point} (hw : SplitDirection G (D.point ∘ contractMap hxy) x y w)
    {a b : V} (ha : DrawingCell G x a) (hb : DrawingCell G y b)
    (hd : Disjoint ({x,a} : Set V) ({y,b} : Set V)) {t : ℝ} (ht : 0 < t) :
    Disjoint
      (segment ℝ (splitPlacement (D.point ∘ contractMap hxy) y w t x)
        (splitPlacement (D.point ∘ contractMap hxy) y w t a))
      (segment ℝ (splitPlacement (D.point ∘ contractMap hxy) y w t y)
        (splitPlacement (D.point ∘ contractMap hxy) y w t b)) := by
  let p := D.point ∘ contractMap hxy
  have hn : x ≠ y ∧ x ≠ b ∧ a ≠ y ∧ a ≠ b := by
    simpa [Set.disjoint_left,and_assoc] using hd
  obtain ⟨f,hfa,hfb,hfw⟩ := hw a b ha hb hn.2.2.1 hn.2.1.symm hn.2.2.2
  change f (p a-p x) ≤ 0 at hfa
  change 0 ≤ f (p b-p x) at hfb
  have hpy : p y = p x := by simp [p,Function.comp_def,contractMap,hxy]
  change Disjoint (segment ℝ (splitPlacement p y w t x) (splitPlacement p y w t a))
    (segment ℝ (splitPlacement p y w t y) (splitPlacement p y w t b))
  rw [splitPlacement_of_ne p y w t hxy,
    splitPlacement_of_ne p y w t hn.2.2.1,splitPlacement_self,hpy]
  by_cases hby : b = y
  · subst b
    rw [splitPlacement_self,hpy,segment_same,Set.disjoint_singleton_right]
    intro hz
    obtain ⟨s,hs,_,he⟩ := SP.segment_mix hz
    have hh : f ((p x + t • w)-p x) ≤ 0 := by
      rw [← he,linear_mix_sub]
      simpa using mul_nonpos_of_nonneg_of_nonpos hs hfa
    have hp := mul_pos ht hfw
    simp only [add_sub_cancel_left,map_smul,smul_eq_mul] at hh
    linarith
  · rw [splitPlacement_of_ne p y w t hby]
    apply disjoint_segment_shift f hfa hfb hfw _ ht
    have hbx : contractMap hxy b ≠ contractMap hxy x := by
      intro he
      rcases contractMap_collision hxy hn.2.1.symm he with ⟨_,he⟩ | ⟨he,_⟩
      · exact hxy he
      · exact hby he
    have hba : contractMap hxy b ≠ contractMap hxy a := by
      intro he
      rcases contractMap_collision hxy hn.2.2.2.symm he with ⟨_,he⟩ | ⟨he,_⟩
      · exact hn.2.2.1 he
      · exact hby he
    have hh := drawing_separated D (contractMap hxy b) (contractMap hxy b)
      (contractMap hxy x) (contractMap hxy a) (Or.inl rfl)
      (drawingCell_map (contractMap hxy) ha) (by simp [hbx,hba])
    simpa only [segment_same,Set.disjoint_singleton_left,p,Function.comp_apply] using hh

/-- Segment pairs disjoint before a continuous perturbation stay disjoint
for all sufficiently small parameter values, uniformly over finitely many
vertex quadruples. -/
theorem eventually_separated_pairs {V : Type*} [Finite V] {p : ℝ → V → Point}
    (hp : Continuous p) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b c d,
      Disjoint (segment ℝ (p 0 a) (p 0 b)) (segment ℝ (p 0 c) (p 0 d)) →
      Disjoint (segment ℝ (p t a) (p t b)) (segment ℝ (p t c) (p t d)) := by
  simp only [Filter.eventually_all]
  intro a b c d hd
  have hc := isClosed_segment_intersection (V := V) a b c d
  have ho : IsOpen {q : V → Point |
      Disjoint (segment ℝ (q a) (q b)) (segment ℝ (q c) (q d))} := by
    convert hc.isOpen_compl using 1
    ext q
    simp
  exact hp.continuousAt.eventually (ho.mem_nhds hd)

private theorem contractMap_disjoint_or_split {V : Type*} [DecidableEq V]
    {x y a b c d : V} (hxy : x ≠ y)
    (hd : Disjoint ({a,b} : Set V) ({c,d} : Set V)) :
    Disjoint ({contractMap hxy a,contractMap hxy b} : Set _)
      {contractMap hxy c,contractMap hxy d} ∨
    (x ∈ ({a,b} : Set V) ∧ y ∈ ({c,d} : Set V)) ∨
    (y ∈ ({a,b} : Set V) ∧ x ∈ ({c,d} : Set V)) := by
  by_cases hh : Disjoint ({contractMap hxy a,contractMap hxy b} : Set _)
      {contractMap hxy c,contractMap hxy d}
  · exact Or.inl hh
  right
  have collision {u v : V} (hu : u ∈ ({a,b} : Set V)) (hv : v ∈ ({c,d} : Set V))
      (he : contractMap hxy u = contractMap hxy v) :
      (x ∈ ({a,b} : Set V) ∧ y ∈ ({c,d} : Set V)) ∨
      (y ∈ ({a,b} : Set V) ∧ x ∈ ({c,d} : Set V)) := by
    have huv : u ≠ v := fun h => Set.disjoint_left.mp hd (h ▸ hu) hv
    rcases contractMap_collision hxy huv he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨hu,hv⟩
    · exact Or.inr ⟨hu,hv⟩
  obtain ⟨z,hz,hz'⟩ := Set.not_disjoint_iff.mp hh
  rcases hz with rfl | rfl <;> rcases hz' with hz' | hz'
  all_goals exact collision (by simp) (by simp) hz'

private theorem drawingCell_symm {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : DrawingCell G a b) : DrawingCell G b a := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- Split an edge contraction by moving just `y`. Explicit local half-plane
inequalities handle the incident cells; openness handles every other pair.
Every sufficiently small positive displacement is a valid drawing. -/
theorem vertex_split_small {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hxy : x ≠ y) (D : StraightLineDrawing (edgeContract G hxy))
    {w : Point} (hw : SplitDirection G (D.point ∘ contractMap hxy) x y w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      SeparatedPlacement G (splitPlacement (D.point ∘ contractMap hxy) y w t) := by
  let p := D.point ∘ contractMap hxy
  have hnear := eventually_separated_pairs (continuous_splitPlacement p y w)
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨ε,hε,?_⟩
  intro t ht htε
  have hfar := hε' (show dist t 0 < ε by simpa [Real.dist_eq,abs_of_pos ht] using htε)
  have hlocal {a b c d : V} (hab : DrawingCell G a b) (hcd : DrawingCell G c d)
      (hd : Disjoint ({a,b} : Set V) ({c,d} : Set V))
      (hx : x ∈ ({a,b} : Set V)) (hy : y ∈ ({c,d} : Set V)) :
      Disjoint (segment ℝ (splitPlacement p y w t a) (splitPlacement p y w t b))
        (segment ℝ (splitPlacement p y w t c) (splitPlacement p y w t d)) := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact split_incident_cells hxy D hw hab hcd hd ht
    · rw [segment_symm ℝ (splitPlacement p y w t c) (splitPlacement p y w t y)]
      apply split_incident_cells hxy D hw hab (drawingCell_symm hcd) _ ht
      simpa only [Set.pair_comm y c] using hd
    · rw [segment_symm ℝ (splitPlacement p y w t a) (splitPlacement p y w t x)]
      apply split_incident_cells hxy D hw (drawingCell_symm hab) hcd _ ht
      simpa only [Set.pair_comm x a] using hd
    · rw [segment_symm ℝ (splitPlacement p y w t a) (splitPlacement p y w t x),
        segment_symm ℝ (splitPlacement p y w t c) (splitPlacement p y w t y)]
      apply split_incident_cells hxy D hw (drawingCell_symm hab) (drawingCell_symm hcd) _ ht
      simpa only [Set.pair_comm x a,Set.pair_comm y c] using hd
  intro a b c d hab hcd hd
  rcases contractMap_disjoint_or_split hxy hd with hh | ⟨hx,hy⟩ | ⟨hy,hx⟩
  · apply hfar a b c d
    simpa only [splitPlacement_zero,p,Function.comp_apply] using
      drawing_separated D _ _ _ _ (drawingCell_map _ hab) (drawingCell_map _ hcd) hh
  · exact hlocal hab hcd hd hx hy
  · exact (hlocal hcd hab hd.symm hx hy).symm

end Lax366914Proofs.DrawingProbe


/- From CyclicVertexSplit.lean -/
/-!
The geometric neighbour-order step in the contraction proof of Diestel,
Chapter 4, Lemma 4.4.3 (convex version: Exercise 19). Rays in one consecutive
block of width at most π can be separated from the complementary block.
This proves the half-plane certificate used by `VertexSplit`; it does not
assume a planar characterization. Identifying such a block from the graph's
facial order remains a separate combinatorial/topological step.
-/

set_option autoImplicit false

namespace Lax366914Proofs.DrawingProbe

open SimpleGraph Lax68.StraightLineDrawings Set

/-- The oriented area of the parallelogram on two vectors. -/
def cross (u v : Point) : ℝ := u.1 * v.2 - u.2 * v.1
/-- The signed side functional for the line through the ray `u`. -/
def crossLinear (u : Point) : Point →ₗ[ℝ] ℝ where
  toFun := cross u
  map_add' a b := by simp [cross]; ring
  map_smul' r a := by simp [cross]; ring

/-- A sector supplies two possible separating lines. A retained neighbour
may lie on either side of the sector; each moved neighbour is inside it. -/
theorem splitDirection_of_sector {V : Type*} {G : SimpleGraph V}
    {p : V → Point} {x y : V} {u v w : Point}
    (hx : ∀ a, DrawingCell G x a → a ≠ y →
      cross u (p a-p x) ≤ 0 ∨ cross (p a-p x) v ≤ 0)
    (hy : ∀ b, DrawingCell G y b → b ≠ x →
      0 ≤ cross u (p b-p x) ∧ 0 ≤ cross (p b-p x) v)
    (hwu : 0 < cross u w) (hwv : 0 < cross w v) :
    SplitDirection G p x y w := by
  intro a b ha hb hay hbx _
  obtain ⟨hbu,hbv⟩ := hy b hb hbx
  rcases hx a ha hay with hau | hav
  · exact ⟨crossLinear u,hau,hbu,hwu⟩
  · refine ⟨-crossLinear v,?_,?_,?_⟩
    all_goals dsimp [crossLinear,cross] at *; linarith
/-- Interchanging the two blocks reverses a valid displacement. Thus the
angular argument can use the smaller of two complementary blocks. -/
theorem splitDirection_swap {V : Type*} {G : SimpleGraph V}
    {p : V → Point} {x y : V} {w : Point} (hxy : p x = p y)
    (h : SplitDirection G p y x w) : SplitDirection G p x y (-w) := by
  intro a b ha hb hay hbx hab
  obtain ⟨f,hb',ha',hw⟩ := h b a hb ha hbx hay hab.symm
  refine ⟨-f,?_,?_,?_⟩
  · simpa [hxy] using neg_nonpos.mpr ha'
  · simpa [hxy] using neg_nonneg.mpr hb'
  · simpa using hw
end Lax366914Proofs.DrawingProbe
