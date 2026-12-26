import PAK.AssembleBase
import PAK.InsertUnion
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finite.Sum

/-!
# A reserve matching for isolated sites

Place parallel unit segments above a finite drawing. A site with no
incident corridor can still use its own segment as its temporary base.
-/
namespace PAK.Geometry.Placement
open Lax68.Planar Lax68.StraightLineDrawings
open scoped Classical

variable {n : ℕ}

def matching (n : ℕ) : SimpleGraph (Post n) :=
  SimpleGraph.fromRel fun u v => ∃ i, u = .inl i ∧ v = .inr i

private def number : Post n → Fin n := Sum.elim id id

private noncomputable def grid (t : ℝ) : Post n → Point
  | .inl i => (i.val,t)
  | .inr i => (i.val,t + 1)

private theorem horizontal (t : ℝ) (x : Post n) : (grid t x).1 = (number x).val := by
  cases x <;> rfl

private theorem above (t : ℝ) (x : Post n) : t ≤ (grid t x).2 := by
  cases x <;> simp [grid]

private theorem grid_injective (t : ℝ) : Function.Injective (grid (n := n) t) := by
  rintro (x|x) (y|y) eq <;> simp [grid, ← Fin.ext_iff] at eq ⊢ <;>
    exact eq

private theorem match_edge {u v : Post n} (e : (matching n).Adj u v) :
    number u = number v ∧ ∀ w : Post n, number u = number w → w = u ∨ w = v := by
  rcases e.2 with ⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩ <;> refine ⟨rfl,?_⟩ <;>
    rintro (j|j) eq <;> change i = j at eq <;> subst j <;> simp

private theorem projection {t : ℝ} {u v : Post n} (e : (matching n).Adj u v) {z : Point}
    (h : z ∈ segment ℝ (grid t u) (grid t v)) : z.1 = (number u).val := by
  obtain ⟨a,b,_,_,s,rfl⟩ := h
  simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,horizontal,(match_edge e).1]
  rw [← add_mul,s,one_mul]

private noncomputable def gridDrawing (n : ℕ) (t : ℝ) : StraightLineDrawing (matching n) where
  point := grid t
  injective := grid_injective t
  noVertexOnEdge := by
    intro a b c e na nb h
    have p := projection e h
    rw [horizontal] at p
    have eq : number a = number c := Fin.ext (Nat.cast_injective p.symm)
    exact ((match_edge e).2 c eq).elim na nb
  disjointEdges := by
    intro a b c d e g sep
    apply Set.disjoint_left.mpr
    intro z h k
    have eq : number a = number c :=
      Fin.ext (Nat.cast_injective ((projection e h).symm.trans (projection g k)))
    exact Set.disjoint_left.mp sep (show c ∈ ({a,b} : Set (Post n)) from
      (match_edge e).2 c eq) (by simp)

variable {V : Type} {G : SimpleGraph V}

private theorem low {p q z : Point} {t : ℝ} (hp : p.2 < t) (hq : q.2 < t)
    (hz : z ∈ segment ℝ p q) : z.2 < t := by
  obtain ⟨a,b,ha,hb,s,rfl⟩ := hz
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have small : a*p.2 + b*q.2 < a*t + b*t := by
    rcases ha.eq_or_lt with h|h
    · rw [← h, zero_add] at s
      rw [← h,s,one_mul,one_mul,zero_mul,zero_mul,zero_add,zero_add]
      exact hq
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp h)
        (mul_le_mul_of_nonneg_left hq.le hb)
  rwa [← add_mul,s,one_mul] at small

private theorem high {p q z : Point} {t : ℝ} (hp : t ≤ p.2) (hq : t ≤ q.2)
    (hz : z ∈ segment ℝ p q) : t ≤ z.2 := by
  obtain ⟨a,b,ha,hb,s,rfl⟩ := hz
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have le := add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
  rwa [← add_mul,s,one_mul] at le

/-- Adjoin a disjoint family of n base edges to an arbitrary graph. -/
def reserve (G : SimpleGraph V) (n : ℕ) : SimpleGraph (V ⊕ Post n) where
  Adj x y := (∃ u v, G.Adj u v ∧ Sum.inl u = x ∧ Sum.inl v = y) ∨
    (∃ u v, (matching n).Adj u v ∧ Sum.inr u = x ∧ Sum.inr v = y)
  symm := by
    constructor
    rintro _ _ (⟨u,v,h,rfl,rfl⟩ | ⟨u,v,h,rfl,rfl⟩)
    · exact .inl ⟨v,u,h.symm,rfl,rfl⟩
    · exact .inr ⟨v,u,h.symm,rfl,rfl⟩
  loopless := by
    constructor
    rintro _ (⟨u,v,h,rfl,e⟩ | ⟨u,v,h,rfl,e⟩)
    · exact h.ne (Sum.inl.inj e.symm)
    · exact h.ne (Sum.inr.inj e.symm)

theorem reserve_planar [Finite V] (n : ℕ) (pl : IsPlanar G) : IsPlanar (reserve G n) := by
  obtain ⟨p⟩ := pl
  obtain ⟨m,hm⟩ := (Set.finite_range fun v => (p.point v).2).bddAbove
  let t := m + 1
  have lt (v : V) : (p.point v).2 < t := lt_of_le_of_lt (hm ⟨v,rfl⟩) (lt_add_one m)
  suffices h : ∃ r : StraightLineDrawing (reserve G n), ∀ i, r.point (.inl i) = p.point i from
    ⟨h.choose⟩
  apply joinDrawings p (gridDrawing n t) Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective
  · rintro (i|i)
    · exact .inl ⟨i,rfl⟩
    · exact .inr ⟨i,rfl⟩
  · exact fun _ _ h => h
  · intro i j
    refine ⟨fun e => (by cases e), fun e => ?_⟩
    have h : p.point i = grid t j := e
    exact ((lt i).not_ge (h.symm ▸ above t j)).elim
  · intro i j w _ _ _ h
    exact (low (lt i) (lt j) h).not_ge (above t w)
  · intro i j w _ _ _ h
    exact (lt w).not_ge (high (above t i) (above t j) h)
  · intro i j k l _ _ _
    exact Set.disjoint_left.mpr fun _ h g =>
      (low (lt i) (lt j) h).not_ge (high (above t k) (above t l) g)

end PAK.Geometry.Placement
