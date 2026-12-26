import Lax512824Proofs.GeoRoles.Halves

/-! Order the endpoints along one axis. For distinct parallel legs the
fixed coordinates differ. On the same leg use the travel order. -/
namespace Lax512824Proofs.GeoRoles.DrawingReview
variable {r : Order} {x y z t : Role}

theorem by_x (h : (x.point r).1 < (z.point r).1 ∧ (x.point r).1 < (t.point r).1 ∧
    (y.point r).1 < (z.point r).1 ∧ (y.point r).1 < (t.point r).1) :
    Apart r x y z t := by
  exact ⟨1, 0, by simpa [score] using h⟩

theorem by_y (h : (x.point r).2 < (z.point r).2 ∧ (x.point r).2 < (t.point r).2 ∧
    (y.point r).2 < (z.point r).2 ∧ (y.point r).2 < (t.point r).2) :
    Apart r x y z t := by
  exact ⟨0, 1, by simpa [score] using h⟩

theorem higher {i j : Nat} (h : i < j) : (parabola i).2 < (parabola j).2 := by
  have hs := Nat.mul_lt_mul_of_lt_of_lt h h
  simp only [Int.ofNat_eq_natCast, parabola, Nat.mul_assoc]
  omega

variable {f : Matrix} {o u : Occ} {l : Leg}

private theorem by_travel
    (a : travel r o l x < travel r o l y)
    (b : travel r o l y < travel r o l z)
    (c : travel r o l z < travel r o l t) : Apart r x y z t := by
  cases l <;> simp only [travel] at a b c
  · split at a <;> rename_i h <;> simp [h] at b c
    · apply by_x; omega
    · apply Apart.swap; apply by_x; omega
  · split at a <;> rename_i h <;> simp [h] at b c
    · apply by_y; omega
    · apply Apart.swap; apply by_y; omega

theorem parallel_halves (ord : Ordered f) (a : Half f o l x y)
    (b : Half f u l z t) (sep : Separate x y z t) : Apart f.order x y z t := by
  by_cases e : o = u
  · subst u
    have ne : (x,y) ≠ (z,t) := fun h => sep.1 (congrArg Prod.fst h)
    rcases steps_order (w := travel f.order o l) (ord o a.1 l).2.1 a.step b.step ne with
      ⟨h,k,h'⟩ | ⟨h,k,h'⟩
    · exact by_travel h (k.resolve_right sep.2.2.1) h'
    · exact (by_travel h (k.resolve_right (Ne.symm sep.2.1)) h').swap
  have diff := a2 f o a.1 u b.1 e
  simp only [List.nodup_cons, List.mem_cons, not_or] at diff
  obtain ⟨hx,hy⟩ := half_ends ord a
  obtain ⟨hz,ht⟩ := half_ends ord b
  cases l <;> simp only [onLeg] at hx hy hz ht
  · by_cases h : leftRank f.order o < leftRank f.order u
    · have := higher h
      apply by_y; omega
    · have := higher (i := leftRank f.order u) (j := leftRank f.order o) (by omega)
      apply Apart.swap; apply by_y; omega
  · simp only [parabola, Int.ofNat_eq_natCast] at hx hy hz ht
    by_cases h : rightRank f.order o < rightRank f.order u
    · apply by_x; omega
    · apply Apart.swap; apply by_x; omega

end Lax512824Proofs.GeoRoles.DrawingReview
