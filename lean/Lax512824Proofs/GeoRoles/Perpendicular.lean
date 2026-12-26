import Lax512824Proofs.GeoRoles.Parallel
import Lax512824Proofs.GeoRoles.LegPositions

/-! Perpendicular gap halves. If a vertical line reaches a horizontal
gap, its crossing cannot already be occupied by a box. The test uses
the entire closed interval, including the two possible midpoint ends. -/
namespace Lax512824Proofs.GeoRoles.DrawingReview

variable {f : Matrix} {o u : Occ} {x y z t : Role}

private theorem avoid_column (ord : Ordered f) (h : Half f o .horizontal x y)
    (hc : (⟨u,o⟩ : Box) ∈ f.diagram.boxes) :
    let k := (parabola (rightRank f.order u)).1
    ((x.point f.order).1 < k ∧ (y.point f.order).1 < k) ∨
    (k < (x.point f.order).1 ∧ k < (y.point f.order).1) := by
  let c : Box := ⟨u,o⟩
  have hp : (Site.box c .a, Site.box c .g) ∈ ports f o .horizontal :=
    (c2 f o h.1 _).1.mpr ⟨c,hc,rfl,rfl⟩
  have hs : (xr c .a,xr c .g) ∈ steps (track f o .horizontal) :=
    (c3 f o h.1 _ _).mpr (Or.inr ⟨_,hp,rfl⟩)
  have hpair := steps_order (ord o h.1 .horizontal).2.1 h.step hs (h.different _ _)
  obtain ⟨_,_,_,_,ha,hg⟩ := port_position f o h.1 .horizontal _ hp
  rcases hpair with ⟨hxy,hy,_⟩ | ⟨_,hx,hxy⟩
  · have hh : travel f.order o .horizontal y ≤ travel f.order o .horizontal (xr c .a) := by
      rcases hy with lt | rfl
      · exact Int.le_of_lt lt
      · exact Int.le_refl _
    change travel f.order o .horizontal (xr c .a) =
      oriented f.order o .horizontal (rightRank f.order u) - 4 at ha
    rw [ha] at hh
    simp only [travel, oriented, axis] at hh hxy
    split at hh <;> rename_i e <;> simp [e] at hxy <;> omega
  · have hh : travel f.order o .horizontal (xr c .g) ≤ travel f.order o .horizontal x := by
      rcases hx with lt | rfl
      · exact Int.le_of_lt lt
      · exact Int.le_refl _
    change travel f.order o .horizontal (xr c .g) =
      oriented f.order o .horizontal (rightRank f.order u) + 4 at hg
    rw [hg] at hh
    simp only [travel, oriented, axis] at hh hxy
    split at hh <;> rename_i e <;> simp [e] at hxy <;> omega

private theorem different_returns (ord : Ordered f) (h : Half f o .horizontal x y)
    (v : Half f u .vertical z t) (ne : o ≠ u) : Apart f.order x y z t := by
  obtain ⟨hx,hy⟩ := half_ends ord h
  obtain ⟨hz,ht⟩ := half_ends ord v
  simp only [onLeg] at hx hy hz ht
  by_cases lt : leftRank f.order o < leftRank f.order u
  · have := higher lt
    apply by_y; omega
  have hn := a2 f o h.1 u v.1 ne
  simp at hn
  by_cases hc : (⟨u,o⟩ : Box) ∈ f.diagram.boxes
  · rcases avoid_column ord h hc with a | a
    · apply by_x; omega
    · apply Apart.swap; apply by_x; omega
  have fail : ¬ (leftRank f.order o < rightRank f.order u ∧
      rightRank f.order u < rightRank f.order o) :=
    fun p => hc ((box_iff f u o).mpr ⟨v.1,h.1,by omega,p⟩)
  rcases show rightRank f.order u < leftRank f.order o ∨
      rightRank f.order o < rightRank f.order u by omega with h₁ | h₂
  · have he := axis_gap .horizontal h₁
    simp only [axis] at he
    apply Apart.swap; apply by_x; omega
  · have he := axis_gap .horizontal h₂
    simp only [axis] at he
    apply by_x; omega

private theorem strict {a b : Int} (h : a ≤ b) (e : a ≠ b) : a < b := by omega

private theorem same_return (ord : Ordered f) (h : Half f o .horizontal x y)
    (v : Half f o .vertical z t) (sep : Separate x y z t) : Apart f.order x y z t := by
  obtain ⟨hx,hy⟩ := half_ends ord h
  obtain ⟨hz,ht⟩ := half_ends ord v
  simp only [onLeg] at hx hy hz ht
  let b := Role.site (.bend o)
  have left (q : Role) (hq : q = x ∨ q = y) (hn : q ≠ b) :
      (q.point f.order).1 < (parabola (rightRank f.order o)).1 := by
    apply strict
    · rcases hq with rfl | rfl <;> omega
    · intro he
      apply hn
      refine half_identify ord h hq (bend_mem f o _) (Prod.ext he ?_)
      change (q.point f.order).2 = (parabola (leftRank f.order o)).2
      rcases hq with rfl | rfl <;> omega
  have above (q : Role) (hq : q = z ∨ q = t) (hn : q ≠ b) :
      (parabola (leftRank f.order o)).2 < (q.point f.order).2 := by
    apply strict
    · rcases hq with rfl | rfl <;> omega
    · intro he
      apply hn
      refine half_identify ord v hq (bend_mem f o _) (Prod.ext ?_ he.symm)
      change (q.point f.order).1 = (parabola (rightRank f.order o)).1
      rcases hq with rfl | rfl <;> omega
  by_cases hb : x = b ∨ y = b
  · have h₁ := above z (.inl rfl) (by unfold Separate at sep; grind)
    have h₂ := above t (.inr rfl) (by unfold Separate at sep; grind)
    apply by_y; omega
  · have h₁ := left x (.inl rfl) (fun e => hb (.inl e))
    have h₂ := left y (.inr rfl) (fun e => hb (.inr e))
    apply by_x; omega

private theorem perpendicular (ord : Ordered f) (h : Half f o .horizontal x y)
    (v : Half f u .vertical z t) (sep : Separate x y z t) : Apart f.order x y z t := by
  by_cases he : o = u
  · subst u; exact same_return ord h v sep
  · exact different_returns ord h v he

theorem half_half (ord : Ordered f) {l k : Leg} (a : Half f o l x y)
    (b : Half f u k z t) (sep : Separate x y z t) : Apart f.order x y z t := by
  cases l <;> cases k
  · exact parallel_halves ord a b sep
  · exact perpendicular ord a b sep
  · exact (perpendicular ord b a sep.swap).swap
  · exact parallel_halves ord a b sep

end Lax512824Proofs.GeoRoles.DrawingReview
