import Lax512824Proofs.GeoRoles.Separation
import Lax512824Proofs.GeoRoles.Ranks

/-! Different boxes lie in disjoint coordinate strips. Within one
box the two diagonal coordinates suffice for all nonincident pairs. -/
namespace Lax512824Proofs.GeoRoles.DrawingReview

theorem offsets (r : Order) (c : Box) (i : Part) :
    let p := (xr c i).point r
    let q := centre r c
    q.1 - 4 ≤ p.1 ∧ p.1 ≤ q.1 + 4 ∧ q.2 - 4 ≤ p.2 ∧ p.2 ≤ q.2 + 4 := by
  have limits : -4 ≤ i.offset.1 ∧ i.offset.1 ≤ 4 ∧
      -4 ≤ i.offset.2 ∧ i.offset.2 ≤ 4 := by cases i <;> decide
  simp only [Role.point, Site.point]
  split <;> split <;> omega

private def diagonal (u v : Int) (i j k l : Part) : Prop :=
  score u v i.offset < score u v k.offset ∧ score u v i.offset < score u v l.offset ∧
  score u v j.offset < score u v k.offset ∧ score u v j.offset < score u v l.offset

/-- In local coordinates, order the two segments by x+y or x-y,
allowing either order. This checks all pairs of the ten listed arcs. -/
private theorem diagonal_table :
    ∀ e ∈ Part.edges, ∀ t ∈ Part.edges,
      e.1 ≠ t.1 → e.1 ≠ t.2 → e.2 ≠ t.1 → e.2 ≠ t.2 →
      diagonal 1 1 e.1 e.2 t.1 t.2 ∨ diagonal 1 (-1) e.1 e.2 t.1 t.2 ∨
      diagonal 1 1 t.1 t.2 e.1 e.2 ∨ diagonal 1 (-1) t.1 t.2 e.1 e.2 := by
  unfold diagonal
  decide

private theorem reflect_diagonal (r : Order) (c : Box) {i j k l : Part} {u v : Int}
    (h : diagonal u v i j k l) : Apart r (xr c i) (xr c j) (xr c k) (xr c l) := by
  let a := if increasing r c.horiz then u else -u
  let b := if increasing r c.vert then -v else v
  have eval (n : Part) : score a b ((xr c n).point r) =
      score a b (centre r c) + score u v n.offset := by
    simp only [a, b, score, Role.point, Site.point, Int.mul_add]
    split <;> split <;> (try simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]) <;>
      omega
  refine ⟨a,b,?_⟩
  simp only [eval]
  unfold diagonal at h
  omega

private theorem one_box {r : Order} {c : Box} {i j k l : Part}
    (hij : (i,j) ∈ Part.edges) (hkl : (k,l) ∈ Part.edges)
    (hs : Separate (xr c i) (xr c j) (xr c k) (xr c l)) :
    Apart r (xr c i) (xr c j) (xr c k) (xr c l) := by
  simp only [Separate, xr, ne_eq, Role.site.injEq, Site.box.injEq, true_and] at hs
  rcases diagonal_table (i,j) hij (k,l) hkl hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 with h|h|h|h
  · exact reflect_diagonal r c h
  · exact reflect_diagonal r c h
  · exact (reflect_diagonal r c h).swap
  · exact (reflect_diagonal r c h).swap

private theorem columns {r : Order} {c d : Box} {i j k l : Part}
    (h : rightRank r c.vert < rightRank r d.vert) :
    Apart r (xr c i) (xr c j) (xr d k) (xr d l) := by
  have h₁ := offsets r c i
  have h₂ := offsets r c j
  have h₃ := offsets r d k
  have h₄ := offsets r d l
  have width : (centre r c).1 + 8 < (centre r d).1 := by
    simp only [Int.ofNat_eq_natCast, centre, parabola]
    omega
  refine ⟨1,0,?_⟩
  simp only [score, Int.one_mul, Int.zero_mul, Int.add_zero]
  omega

private theorem rows {r : Order} {c d : Box} {i j k l : Part}
    (h : leftRank r c.horiz < leftRank r d.horiz) :
    Apart r (xr c i) (xr c j) (xr d k) (xr d l) := by
  have h₁ := offsets r c i
  have h₂ := offsets r c j
  have h₃ := offsets r d k
  have h₄ := offsets r d l
  have height : (centre r c).2 + 8 < (centre r d).2 := by
    have hsq := Nat.mul_lt_mul_of_lt_of_lt h h
    simp only [Int.ofNat_eq_natCast, centre, parabola, Nat.mul_assoc]
    omega
  refine ⟨0,1,?_⟩
  simp only [score, Int.one_mul, Int.zero_mul, Int.zero_add]
  omega

theorem box_box {f : Matrix} {c d : Box} {i j k l : Part}
    (hc : c ∈ f.diagram.boxes) (hd : d ∈ f.diagram.boxes)
    (hij : (i,j) ∈ Part.edges) (hkl : (k,l) ∈ Part.edges)
    (hs : Separate (xr c i) (xr c j) (xr d k) (xr d l)) :
    Apart f.order (xr c i) (xr c j) (xr d k) (xr d l) := by
  obtain ⟨hv,hh,_⟩ := (box_iff f c.vert c.horiz).mp hc
  obtain ⟨hv',hh',_⟩ := (box_iff f d.vert d.horiz).mp hd
  by_cases h : c.vert = d.vert
  · by_cases he : c.horiz = d.horiz
    · have eq : c = d := by cases c; cases d; simp_all
      subst d
      exact one_box hij hkl hs
    · have nd := a2 f c.horiz hh d.horiz hh' he
      simp at nd
      rcases Nat.lt_or_gt_of_ne nd.1.2.1 with lo|hi
      · exact rows lo
      · exact Apart.swap (rows hi)
  · have nd := a2 f c.vert hv d.vert hv' h
    simp at nd
    rcases Nat.lt_or_gt_of_ne nd.2.1.2 with lo|hi
    · exact columns lo
    · exact Apart.swap (columns hi)

end Lax512824Proofs.GeoRoles.DrawingReview
