import Lax366914.Geography

/-!
Color a vertex by whether its distance from the start is even. Each of n
rounds marks every vertex already marked or joined to a marked vertex by
two undirected edges. A shortest path is simple, so n rounds suffice.
-/

namespace Lax366914Proofs.NKPoly

open Lax366914.Geography Lax434930.PolynomialTime
open scoped Classical

def near (G : Input) (u v : Fin G.n) : Prop := G.arc u v ∨ G.arc v u

def mark (G : Input) : ℕ → Fin G.n → Prop
  | 0, u => u = G.start
  | r + 1, u => mark G r u ∨ ∃ v w, near G u v ∧ near G v w ∧ mark G r w

noncomputable def color (G : Input) (v : Fin G.n) : Bool := decide (mark G G.n v)

section
variable {G : Input} {b : Fin G.n → Bool}

private theorem different (hb : Bipartition G b) {u v : Fin G.n} (h : near G u v) :
    b u ≠ b v := h.elim (hb u v) (fun e => (hb v u e).symm)

private theorem two_edges (hb : Bipartition G b) {u v w : Fin G.n}
    (h : near G u v) (h' : near G v w) : b u = b w := by
  have h₁ := different hb h
  have h₂ := different hb h'
  revert h₁ h₂
  cases b u <;> cases b v <;> cases b w <;> decide

private theorem mark_sound (hb : Bipartition G b) (r : ℕ) (u : Fin G.n) (h : mark G r u) :
    b u = b G.start := by
  induction r generalizing u with
  | zero => exact congrArg b h
  | succ r ih =>
    rcases h with hu | ⟨v,w,h₁,h₂,hw⟩
    · exact ih u hu
    · exact (two_edges hb h₁ h₂).trans (ih w hw)

private theorem start_marked (G : Input) (r : ℕ) : mark G r G.start := by
  induction r with
  | zero => exact rfl
  | succ r ih => exact Or.inl ih

private theorem mark_complete (hb : Bipartition G b) (r : ℕ) {u v : Fin G.n}
    (p : (underlying G).Walk u v) (hv : v = G.start)
    (hl : p.length ≤ r) (hc : b u = b G.start) : mark G r u := by
  induction r generalizing u v with
  | zero =>
    cases p with
    | nil => exact hv
    | cons _ _ => simp at hl
  | succ r ih =>
    cases p with
    | nil => exact hv.symm ▸ start_marked G (r + 1)
    | @cons u x v hx p =>
      cases p with
      | nil => exact (different hb hx.2 (hc.trans (congrArg b hv.symm))).elim
      | @cons x y v hy p =>
        refine Or.inr ⟨x,y,hx.2,hy.2,ih p hv ?_ ?_⟩
        · simp only [SimpleGraph.Walk.length_cons] at hl
          omega
        · exact (two_edges hb hx.2 hy.2).symm.trans hc

end

theorem color_valid (G : Input) (h : Valid G) : Bipartition G (color G) := by
  obtain ⟨b,hb⟩ := h.1.2.1
  have char (u : Fin G.n) : color G u = true ↔ b u = b G.start := by
    rw [color, decide_eq_true_eq]
    refine ⟨mark_sound hb _ _, fun hc => ?_⟩
    obtain ⟨p,hp⟩ := h.2.1.exists_isPath u G.start
    exact mark_complete hb G.n p rfl (Nat.le_of_lt (by simpa using hp.length_lt)) hc
  intro u v e heq
  have diff := hb u v e
  have same : b u = b G.start ↔ b v = b G.start := by rw [← char, ← char, heq]
  revert diff same
  cases b u <;> cases b v <;> cases b G.start <;> decide

end Lax366914Proofs.NKPoly
