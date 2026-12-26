import Lax366914Proofs.DrawingProbe
import Mathlib.Data.Finset.Max

/-!
Step S. Select the first ray on the left by a finite maximum, with no angles
or circular ordering. The same selection also accommodates a pendant edge.
-/

set_option autoImplicit false
noncomputable section
namespace Lax366914Proofs.Geo

open Lax366914Proofs.DrawingProbe Lax68.StraightLineDrawings

private def dotS (u v : Point) : ℝ := u.1 * v.1 + u.2 * v.2

private lemma dotS_pos {u : Point} (hu : u ≠ 0) : 0 < dotS u u := by
  unfold dotS
  by_cases h : u.1 = 0
  · have hn : u.2 ≠ 0 := fun hz => hu (Prod.ext h hz)
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hn)
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

private lemma first_left_S {u a b : Point} (hu : u ≠ 0)
    (ha : 0 < cross u a) (hb : 0 < cross u b)
    (h : dotS u a / cross u a ≤ dotS u b / cross u b) : cross a b ≤ 0 := by
  have heq : dotS u u * cross a b =
      dotS u a * cross u b - dotS u b * cross u a := by
    unfold dotS cross
    ring
  exact nonpos_of_mul_nonpos_right
    (heq.trans_le (sub_nonpos.mpr ((div_le_div_iff₀ ha hb).mp h))) (dotS_pos hu)

/-- A sector free of retained rays in its strict interior. The ray u of
the attachment forms one of its boundaries. -/
private lemma empty_sector_S {V : Type*} (F : Finset V) (r : V → Point)
    {u : Point} (hu : u ≠ 0) :
    ∃ l m : Point, 0 < cross l m ∧
      (∀ a ∈ F, cross l (r a) ≤ 0 ∨ cross (r a) m ≤ 0) ∧
      0 ≤ cross l u ∧ 0 ≤ cross u m := by
  classical
  have hrot : 0 < cross u (-u.2, u.1) := by
    have : cross u (-u.2, u.1) = dotS u u := by unfold cross dotS; ring
    rw [this]
    exact dotS_pos hu
  have hneg : 0 < cross (u.2,-u.1) u := by
    have : cross (u.2,-u.1) u = dotS u u := by unfold cross dotS; ring
    rw [this]
    exact dotS_pos hu
  have hz : 0 ≤ cross u u := by simp [cross, mul_comm]
  let left := F.filter fun a => 0 < cross u (r a)
  by_cases hleft : left.Nonempty
  · by_cases hright : ∃ a ∈ F, cross u (r a) < 0
    · obtain ⟨b,hb,hmax⟩ := left.exists_max_image
        (fun a => dotS u (r a) / cross u (r a)) hleft
      have hb' := (Finset.mem_filter.mp hb).2
      refine ⟨u,r b,hb',?_,hz,hb'.le⟩
      intro a ha
      rcases le_or_gt (cross u (r a)) 0 with he | he
      · exact .inl he
      · exact .inr (first_left_S hu he hb' (hmax a (Finset.mem_filter.mpr ⟨ha,he⟩)))
    · refine ⟨(u.2,-u.1),u,hneg,?_,hneg.le,hz⟩
      intro a ha
      right
      have h : 0 ≤ cross u (r a) := le_of_not_gt fun ht => hright ⟨a,ha,ht⟩
      unfold cross at *
      linarith
  · refine ⟨u,(-u.2,u.1),hrot,?_,hz,hrot.le⟩
    intro a ha
    exact .inl (le_of_not_gt fun he => hleft ⟨a,Finset.mem_filter.mpr ⟨ha,he⟩⟩)

private lemma sector_split_S {V : Type*} [Finite V] {H : SimpleGraph V}
    (p : V → Point) {x y : V} {u : Point} (hxy : p x = p y) (hu : u ≠ 0)
    (hy : ∀ b, H.Adj y b → b ≠ x → p b - p x = u) :
    ∃ w, SplitDirection H p x y w := by
  classical
  let _ := Fintype.ofFinite V
  let F := Finset.univ.filter fun a => H.Adj x a ∧ a ≠ y
  obtain ⟨l,m,hpos,hfree,hl,hm⟩ := empty_sector_S F (fun a => p a - p x) hu
  refine ⟨l + m, splitDirection_of_sector (u := l) (v := m) ?_ ?_ ?_ ?_⟩
  · intro a ha hay
    rcases ha with rfl | ha
    · left; simp [cross]
    · exact hfree a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hay⟩)
  · intro b hb hbx
    rcases hb with rfl | hb
    · simp [hxy,cross]
    · rw [hy b hb hbx]
      exact ⟨hl,hm⟩
  · have : cross l (l + m) = cross l m := by simp [cross]; ring
    exact this.symm ▸ hpos
  · have : cross (l + m) m = cross l m := by simp [cross]; ring
    exact this.symm ▸ hpos

/-- Split toward a single attachment on an old edge. -/
lemma stack_direction {V : Type*} [Finite V] [DecidableEq V] {G H : SimpleGraph V}
    (D : StraightLineDrawing G) {x y P : V} (hxP : G.Adj x P)
    (hxy : x ≠ y) (hPy : P ≠ y)
    (_hx : ∀ a, H.Adj x a → a ≠ y → G.Adj x a)
    (hy : ∀ a, H.Adj y a → a ≠ x → a = P) :
    ∃ w, SplitDirection H (fun a => if a = y then D.point x else D.point a) x y w := by
  apply sector_split_S _ (u := D.point P - D.point x)
  · simp [hxy]
  · exact sub_ne_zero.mpr (D.injective.ne hxP.ne.symm)
  · intro b hb hbx
    rw [hy b hb hbx]
    simp [hxy,hPy]

/-- Inserting a pendant needs an empty sector only. At an isolated base
we may use any nonzero reference vector. -/
lemma pendant_direction {V : Type*} [Finite V] [DecidableEq V] {G H : SimpleGraph V}
    (D : StraightLineDrawing G) {x y : V} (hxy : x ≠ y)
    (hx : ∀ a, H.Adj x a → a ≠ y → G.Adj x a)
    (hy : ∀ a, H.Adj y a → a ≠ x → False) :
    ∃ w, SplitDirection H (fun a => if a = y then D.point x else D.point a) x y w := by
  by_cases h : ∃ P, H.Adj x P ∧ P ≠ y
  · obtain ⟨P,hP,hPy⟩ := h
    exact stack_direction D (hx P hP hPy) hxy hPy hx
      (fun a ha hax => (hy a ha hax).elim)
  · apply sector_split_S _ (u := (1,0))
    · simp [hxy]
    · simp
    · exact fun a ha hax => (hy a ha hax).elim

end Lax366914Proofs.Geo
