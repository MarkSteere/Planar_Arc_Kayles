import Lax512824Proofs.GeoRoles.BasePoints

/-! A secant through two base points puts every point outside their rank
interval strictly above the line. Equal ranks give the tangent at one point.
This also treats the point against segment cases. -/
namespace Lax512824Proofs.GeoRoles.DrawingReview

def secant (i j : Nat) (p : Point) : Int :=
  score (-((i : Int) + j)) 1 p + 16 * (i : Int) * j

theorem secant_eval (i j k : Nat) :
    secant i j (parabola k) = 16 * ((k : Int) - i) * ((k : Int) - j) := by
  simp only [secant, score, parabola, Int.ofNat_eq_natCast, Int.natCast_mul]
  grind

private theorem secant_pos {i j k : Nat}
    (h : (k < i ∧ k < j) ∨ (i < k ∧ j < k)) :
    0 < secant i j (parabola k) := by
  rw [secant_eval, Int.mul_assoc]
  apply Int.mul_pos (by decide)
  rcases h with h | h
  · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
  · exact Int.mul_pos (by omega) (by omega)

theorem tangent_min (i k : Nat) : 0 ≤ secant i i (parabola k) ∧
    (secant i i (parabola k) = 0 → k = i) := by
  by_cases h : k = i
  · subst k
    simp [secant_eval]
  · have h' : 0 < secant i i (parabola k) := secant_pos (by omega)
    omega

private theorem outside_base {f : Matrix} {a b c d : Base}
    (ha : a ∈ f.order) (hb : b ∈ f.order) (hc : c ∈ f.order) (hd : d ∈ f.order)
    (h : (f.order.idxOf c < low f.order (a,b) ∨ high f.order (a,b) < f.order.idxOf c) ∧
         (f.order.idxOf d < low f.order (a,b) ∨ high f.order (a,b) < f.order.idxOf d)) :
    Apart f.order (br a) (br b) (br c) (br d) := by
  let i := f.order.idxOf a
  let j := f.order.idxOf b
  have ha' : secant i j ((br a).point f.order) = 0 := by
    simp [base_point ha, i, secant_eval]
  have hb' : secant i j ((br b).point f.order) = 0 := by
    simp [base_point hb, j, secant_eval]
  simp only [low, high] at h
  have hc' : 0 < secant i j ((br c).point f.order) := by
    rw [base_point hc]
    exact secant_pos (by unfold i j; omega)
  have hd' : 0 < secant i j ((br d).point f.order) := by
    rw [base_point hd]
    exact secant_pos (by unfold i j; omega)
  refine ⟨-((i : Int) + j), 1, ?_⟩
  unfold secant at ha' hb' hc' hd'
  omega

private theorem no_alternation {f : Matrix} {a b c d : Base}
    (nonalt : ∀ e ∈ f.baseEdges, ∀ t ∈ f.baseEdges,
      ¬ (low f.order e < low f.order t ∧ low f.order t < high f.order e ∧
        high f.order e < high f.order t))
    (hab : BaseSide f a b) (hcd : BaseSide f c d) :
    ¬ (low f.order (a,b) < low f.order (c,d) ∧ low f.order (c,d) < high f.order (a,b) ∧
        high f.order (a,b) < high f.order (c,d)) := by
  rcases hab with e | ⟨rfl,_⟩
  · rcases hcd with t | ⟨rfl,_⟩
    · exact nonalt _ e _ t
    · simp only [low, high]; omega
  · simp only [low, high]; omega

private theorem ranks_outside {i j k l : Nat}
    (h : min i j < min k l)
    (h₁ : i ≠ k) (h₂ : i ≠ l) (h₃ : j ≠ k) (h₄ : j ≠ l)
    (hne : ¬ (min i j < min k l ∧ min k l < max i j ∧ max i j < max k l)) :
    (i < min k l ∨ max k l < i) ∧ (j < min k l ∨ max k l < j) := by
  omega

theorem base_base {f : Matrix} {a b c d : Base}
    (nonalt : ∀ e ∈ f.baseEdges, ∀ t ∈ f.baseEdges,
      ¬ (low f.order e < low f.order t ∧ low f.order t < high f.order e ∧
        high f.order e < high f.order t))
    (hab : BaseSide f a b) (hcd : BaseSide f c d)
    (hs : Separate (br a) (br b) (br c) (br d)) :
    Apart f.order (br a) (br b) (br c) (br d) := by
  obtain ⟨ha,hb⟩ := hab.members
  obtain ⟨hc,hd⟩ := hcd.members
  have diff {x y : Base} (hx : x ∈ f.order) (hy : y ∈ f.order) (ne : br x ≠ br y) :
      f.order.idxOf x ≠ f.order.idxOf y := fun e => ne (congrArg br (rank_inj hx hy e))
  have ac := diff ha hc hs.1
  have ad := diff ha hd hs.2.1
  have bc := diff hb hc hs.2.2.1
  have bd := diff hb hd hs.2.2.2
  by_cases h : low f.order (a,b) < low f.order (c,d)
  · exact (outside_base hc hd ha hb
      (ranks_outside h ac ad bc bd (no_alternation nonalt hab hcd))).swap
  · have h' : low f.order (c,d) < low f.order (a,b) := by
      simp only [low] at h ⊢
      omega
    exact outside_base ha hb hc hd
      (ranks_outside h' (Ne.symm ac) (Ne.symm bc) (Ne.symm ad) (Ne.symm bd)
        (no_alternation nonalt hcd hab))

end Lax512824Proofs.GeoRoles.DrawingReview
