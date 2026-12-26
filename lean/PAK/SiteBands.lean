import PAK.SiteLine

/-!
# Separating distinct copies of a site
The separator for a pair passes through the post of the upper segment,
or through A when that segment has two tree endpoints. The lower segment
may touch this separator only at the chosen post.
-/
namespace PAK.Geometry.Site
open Lax68.StraightLineDrawings
noncomputable section

def anchor (r : Bool) : ZP := if r then b else a

def wall (k : Fin 38) (r : Bool) : Plane :=
  let m : ℝ := 2*(k.val : ℝ)+3
  if r then (m,2,-m*200000) else (-m,2,0)

variable {k l : Fin 38} {p q s t : ZP}

theorem wall_anchor (k : Fin 38) (r : Bool) :
    atPt (wall k r) (liftP (anchor r)) = 0 := by
  rw [at_lift]
  cases r <;> norm_num [wall,anchor,a,b]
  ring

theorem wall_other (k : Fin 38) (r : Bool) :
    atPt (wall k r) (liftP (anchor (!r))) < 0 := by
  rw [at_lift]
  cases r <;> norm_num [wall,anchor,a,b] <;> linarith [Nat.cast_nonneg (α := ℝ) k.val]

theorem wall_low (r : Bool) (ok : within k p = true) :
    atPt (wall k r) (liftP p) < 0 := by
  unfold within at ok
  obtain ⟨_,le,_,_,_,_,h,_,g⟩ := of_decide_eq_true ok
  have hh := (Nat.cast_lt (α := ℝ)).mpr h
  have gg := (Nat.cast_lt (α := ℝ)).mpr g
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub le.le] at gg
  push_cast at hh gg
  rw [at_lift]
  cases r <;> simp only [wall, Bool.false_eq_true, if_false, if_true] <;> linarith

theorem wall_high (r : Bool) (kl : k < l) (ok : within l p = true) :
    0 < atPt (wall k r) (liftP p) := by
  unfold within at ok
  obtain ⟨_,le,_,_,_,h,_,g,_⟩ := of_decide_eq_true ok
  have lt : 2*k.val+3 ≤ 2*l.val+1 := by omega
  have hh := (Nat.cast_lt (α := ℝ)).mpr (lt_of_le_of_lt (Nat.mul_le_mul_right _ lt) h)
  have gg := (Nat.cast_lt (α := ℝ)).mpr (lt_of_le_of_lt (Nat.mul_le_mul_right _ lt) g)
  rw [Nat.cast_mul,Nat.cast_sub le.le] at gg
  push_cast at hh gg
  rw [at_lift]
  cases r <;> simp only [wall, Bool.false_eq_true, if_false, if_true] <;> linarith

theorem triangle (ok : within k p = true) :
    0 < (liftP p).2 ∧ (liftP p).2 < (liftP p).1 ∧ (liftP p).1 + (liftP p).2 < 1 := by
  unfold within at ok
  obtain ⟨_,_,z,g,t,_⟩ := of_decide_eq_true ok
  have a₁ := (Nat.cast_lt (α := ℝ)).mpr z
  have a₂ := (Nat.cast_lt (α := ℝ)).mpr g
  have a₃ := (Nat.cast_lt (α := ℝ)).mpr t
  push_cast at a₁ a₂ a₃
  simp only [liftP]
  constructor
  · linarith
  constructor <;> linarith

def Belongs (k : Fin 38) (p : ZP) := p = a ∨ p = b ∨ within k p = true

theorem bottom (r : Bool) (h : Belongs k p) :
    atPt (wall k r) (liftP p) ≤ 0 ∧
    (p ≠ anchor r → atPt (wall k r) (liftP p) < 0) := by
  by_cases e : p = anchor r
  · rw [e,wall_anchor]; simp
  have lt : atPt (wall k r) (liftP p) < 0 := by
    rcases h with h|h|h
    · subst p
      cases r
      · exact (e rfl).elim
      · exact wall_other k true
    · subst p
      cases r
      · exact wall_other k false
      · exact (e rfl).elim
    · exact wall_low r h
  exact ⟨lt.le, fun _ => lt⟩

private theorem on_neg (f : Plane) {x y z : Point} (hx : atPt f x < 0)
    (hy : atPt f y < 0) (hz : z ∈ segment ℝ x y) : atPt f z < 0 := by
  obtain ⟨c,d,hc,hd,e,r⟩ := on_segment f hz
  rw [r]
  rcases eq_or_lt_of_le hc with H|H
  · rw [← H,zero_mul,zero_add]
    exact mul_neg_of_pos_of_neg (by linarith) hy
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg H hx) (mul_nonpos_of_nonneg_of_nonpos hd hy.le)

theorem bands_apart (kl : k < l) (hp : Belongs k p) (hq : within k q = true)
    (hs : Belongs l s) (ht : within l t = true) (ne : p ≠ s) :
    Disjoint (segment ℝ (liftP p) (liftP q)) (segment ℝ (liftP s) (liftP t)) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  by_cases H : ∃ r, s = anchor r
  · obtain ⟨r,rfl⟩ := H
    have lo := on_neg _ ((bottom r hp).2 ne) (wall_low r hq) hz
    obtain ⟨x,y,_,hy,_,e⟩ := on_segment (wall k r) hz'
    rw [e,wall_anchor,mul_zero,zero_add] at lo
    exact lo.not_ge (mul_nonneg hy (wall_high r kl ht).le)
  · have good : within l s = true := by
      rcases hs with h|h|h
      · exact (H ⟨false,h⟩).elim
      · exact (H ⟨true,h⟩).elim
      · exact h
    have hi := on_pos _ (wall_high false kl good) (wall_high false kl ht) hz'
    obtain ⟨x,y,hx,hy,_,e⟩ := on_segment (wall k false) hz
    rw [e] at hi
    exact hi.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hx (bottom false hp).1)
      (mul_nonpos_of_nonneg_of_nonpos hy (wall_low false hq).le))

theorem distinct_band (hk : within k p = true) (hl : within l p = true) : k = l := by
  rcases lt_trichotomy k l with e|e|e
  · exact ((wall_low false hk).not_ge (wall_high false e hl).le).elim
  · exact e
  · exact ((wall_low false hl).not_ge (wall_high false e hk).le).elim

end
end PAK.Geometry.Site
