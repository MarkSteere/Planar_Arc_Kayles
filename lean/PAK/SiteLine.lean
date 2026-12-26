import PAK.SiteModel
import PAK.SiteCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Integer separating-line certificates for real line segments. -/
namespace PAK.Geometry.Site
open Lax68.StraightLineDrawings
noncomputable section

def liftP (p : ZP) : Point := (p.1 / (200000:ℝ), p.2 / (10000000:ℝ))

theorem lift_inj : Function.Injective liftP := by
  intro p q h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp [liftP] at hx hy
  exact Prod.ext hx hy

abbrev Plane := ℝ × ℝ × ℝ
def atPt (l : Plane) (p : Point) :=
  l.1 * (200000 * p.1) + l.2.1 * (10000000 * p.2) + l.2.2

theorem at_lift (l : Plane) (p : ZP) :
    atPt l (liftP p) = l.1 * (p.1:ℝ) + l.2.1 * (p.2:ℝ) + l.2.2 := by
  unfold atPt liftP
  dsimp
  ring

theorem on_segment (l : Plane) {p q z : Point} (hz : z ∈ segment ℝ p q) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y=1 ∧ atPt l z = x*atPt l p + y*atPt l q := by
  obtain ⟨x,y,hx,hy,e,rfl⟩ := hz
  refine ⟨x,y,hx,hy,e,?_⟩
  simp only [atPt,Prod.fst_add, Prod.snd_add, Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination -l.2.2 * e

theorem on_pos (l : Plane) {p q z : Point} (hp : 0 < atPt l p) (hq : 0 < atPt l q)
    (hz : z ∈ segment ℝ p q) : 0 < atPt l z := by
  obtain ⟨x,y,hx,hy,e,eq⟩ := on_segment l hz
  rw [eq]
  rcases eq_or_lt_of_le hx with h|h
  · rw [← h,zero_mul,zero_add]
    exact mul_pos (by linarith) hq
  · exact add_pos_of_pos_of_nonneg (mul_pos h hp) (mul_nonneg hy hq.le)

def through (p q : ZP) : Plane :=
  ((p.2:ℝ)-q.2, (q.1:ℝ)-p.1, (p.1:ℝ)*q.2-(p.2:ℝ)*q.1)

theorem on_base (p q : ZP) {z : Point} (hz : z ∈ segment ℝ (liftP p) (liftP q)) :
    atPt (through p q) z = 0 := by
  obtain ⟨x,y,_,_,_,eq⟩ := on_segment (through p q) hz
  rw [eq, at_lift,at_lift]
  simp only [through]
  ring

theorem goes_left {p q r : ZP} (h : left p q r = true) :
    0 < atPt (through p q) (liftP r) := by
  have h' : (plus q p r : ℝ) < (plus p q r : ℝ) :=
    Nat.cast_lt.mpr (of_decide_eq_true h)
  rw [at_lift]
  simp only [through,plus,Nat.cast_add,Nat.cast_mul] at h' ⊢
  linarith

theorem side_disjoint {p q r s : ZP} (h : side p q r s = true) :
    Disjoint (segment ℝ (liftP p) (liftP q)) (segment ℝ (liftP r) (liftP s)) := by
  rw [Set.disjoint_left]
  intro z hz ht
  simp only [side,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact (on_pos _ (goes_left a) (goes_left b) ht).ne' (on_base p q hz)
  · rw [segment_symm] at hz
    exact (on_pos _ (goes_left a) (goes_left b) ht).ne' (on_base q p hz)

theorem pair_ok {p q r s : ZP} (h : clearPair (p,q) (r,s) = true)
    (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) :
    Disjoint (segment ℝ (liftP p) (liftP q)) (segment ℝ (liftP r) (liftP s)) := by
  simp only [clearPair,Bool.or_eq_true,beq_iff_eq,pr,ps,qr,qs,false_or] at h
  exact h.elim side_disjoint (fun t => (side_disjoint t).symm)

theorem point_ok {p q r : ZP} (h : clearPoint (p,q) r = true)
    (pr : p ≠ r) (qr : q ≠ r) : liftP r ∉ segment ℝ (liftP p) (liftP q) := by
  simp only [clearPoint,Bool.or_eq_true,beq_iff_eq,pr,qr,false_or] at h
  intro hz
  rcases h with e|e
  · exact (goes_left e).ne' (on_base p q hz)
  · rw [segment_symm] at hz
    exact (goes_left e).ne' (on_base q p hz)
end
end PAK.Geometry.Site
