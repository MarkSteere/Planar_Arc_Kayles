import Lax783278.Grundy
import Mathlib.Data.Finset.Image

/-!
---
title: Impartial Node Kayles and its Sprague–Grundy value
type: definition and claim
---
A position consists of the surviving vertices $S$ of a simple undirected
graph $G$. Either player may choose any vertex in $S$, including an isolated
vertex. The move removes the chosen vertex and all its surviving neighbors.
The player with no legal move loses.

A position is winning if some move leaves the opponent a losing position.
Separately, its Sprague–Grundy value is the least natural number missing
from the set of values of its immediate successors. Both recursions need
at most $|S|$ moves because each move removes at least one vertex.
The claim is that the player to move wins exactly when the value is nonzero.
-/

namespace Lax366914.NodeKayles

open scoped Classical

variable {V : Type}

/-- The surviving vertices after choosing a legal vertex v. -/
noncomputable def move (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  S.filter fun w => w ≠ v ∧ ¬ G.Adj v w

/-- Normal play with at most the indicated number of moves remaining. -/
def WinningAfter (G : SimpleGraph V) : ℕ → Finset V → Prop
  | 0, _ => False
  | rounds + 1, S => ∃ v ∈ S, ¬ WinningAfter G rounds (move G S v)

/-- A winning strategy for the next player under the ordinary deletion rule. -/
def Winning (G : SimpleGraph V) (S : Finset V) : Prop :=
  WinningAfter G S.card S

/-- The value after the specified number of rounds of backward induction. -/
noncomputable def valueAfter (G : SimpleGraph V) : ℕ → Finset V → ℕ
  | 0, _ => 0
  | rounds + 1, S =>
      Lax783278.Grundy.mex (S.image fun v => valueAfter G rounds (move G S v))

/-- The Sprague–Grundy value of the position. -/
noncomputable def value (G : SimpleGraph V) (S : Finset V) : ℕ :=
  valueAfter G S.card S

/-- The set of values attainable in one move. -/
noncomputable def options (G : SimpleGraph V) (S : Finset V) : Finset ℕ :=
  S.image fun v => value G (move G S v)

axiom winning_iff (G : SimpleGraph V) (S : Finset V) :
  Winning G S ↔ value G S ≠ 0

end Lax366914.NodeKayles
