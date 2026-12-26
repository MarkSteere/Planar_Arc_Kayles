import Lax512824Proofs.GeoRoles.Separation

/-! A strictly increasing coordinate along a track distinguishes its roles.
Two distinct steps can touch at one shared role, but cannot overlap. -/
namespace Lax512824Proofs.GeoRoles.DrawingReview

private theorem first_step {x y : Role} {ys : List Role} {w : Role → Int}
    (h : (x :: ys).Pairwise (fun a b => w a + 4 ≤ w b)) (hy : y ∈ x :: ys) :
    w x < w y ∨ x = y := by
  rcases List.mem_cons.mp hy with rfl | h'
  · exact Or.inr rfl
  have := (List.pairwise_cons.mp h).1 y h'
  omega

theorem track_inj {xs : List Role} {w : Role → Int} {x y : Role}
    (h : xs.Pairwise (fun a b => w a + 4 ≤ w b)) (hx : x ∈ xs) (hy : y ∈ xs)
    (he : w x = w y) : x = y := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact (first_step h hy).resolve_left (by omega)
    rcases List.mem_cons.mp hy with rfl | hys
    · have := (List.pairwise_cons.mp h).1 x hxs
      omega
    exact ih (List.pairwise_cons.mp h).2 hxs hys

theorem step_lt {xs : List Role} {w : Role → Int} {x y : Role}
    (h : xs.Pairwise (fun a b => w a + 4 ≤ w b)) (a : (x,y) ∈ steps xs) :
    w x < w y := by
  induction xs with
  | nil => simp [steps] at a
  | cons p ps ih =>
    cases ps with
    | nil => simp [steps] at a
    | cons q qs =>
      change (x,y) ∈ (p,q) :: steps (q :: qs) at a
      rcases List.mem_cons.mp a with e | a
      · cases e
        have := (List.pairwise_cons.mp h).1 y (by simp)
        omega
      exact ih (List.pairwise_cons.mp h).2 a

theorem steps_order {xs : List Role} {w : Role → Int} {x y z t : Role}
    (h : xs.Pairwise (fun a b => w a + 4 ≤ w b))
    (a : (x,y) ∈ steps xs) (b : (z,t) ∈ steps xs) (hne : (x,y) ≠ (z,t)) :
    (w x < w y ∧ (w y < w z ∨ y = z) ∧ w z < w t) ∨
    (w z < w t ∧ (w t < w x ∨ t = x) ∧ w x < w y) := by
  have hxy := step_lt h a
  have hzt := step_lt h b
  induction xs with
  | nil => simp [steps] at a
  | cons p ps ih =>
    cases ps with
    | nil => simp [steps] at a
    | cons q qs =>
      have h' := (List.pairwise_cons.mp h).2
      change (x,y) ∈ (p,q) :: steps (q :: qs) at a
      change (z,t) ∈ (p,q) :: steps (q :: qs) at b
      rcases List.mem_cons.mp a with ea | ha <;> rcases List.mem_cons.mp b with eb | hb
      · exact (hne (ea.trans eb.symm)).elim
      · cases ea
        exact Or.inl ⟨hxy, first_step h' (steps_mem hb).1, hzt⟩
      · cases eb
        exact Or.inr ⟨hzt, first_step h' (steps_mem ha).1, hxy⟩
      · exact ih h' ha hb

end Lax512824Proofs.GeoRoles.DrawingReview
