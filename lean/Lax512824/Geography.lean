import Lax68.Planar
import Lax434930.PolynomialTime
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

/-!
---
title: Directed vertex Geography and its binary encoding
type: definition
---
The first player spends the first turn marking the designated start.
The next player must follow an outgoing arc to an unvisited vertex and
mark it. Play continues from the new vertex. A player who cannot move
loses. The predicate `Winning` refers to the player about to move from
the already marked start. The first player therefore wins exactly when
`Winning` is false. Each move visits a new vertex, so $n$ rounds suffice.

The class `OriginalClass` requires a planar underlying simple graph and
a coloring with two colors in which the ends of every arc differ.
At each vertex the number of entering arcs plus the number of leaving
arcs is at most three. Opposite arcs count separately. The graph need
not be connected. The start has no additional degree restriction.

The encoding begins with $1^n0$. The next $n$ bits have a single one at
the designated start. The remaining $n^2$ bits give the directed
adjacency matrix in row order, with a row for each tail. Vertex labels
run from $0$ to $n-1$.
-/

namespace Lax512824.Geography

open scoped Classical
open Lax434930.PolynomialTime

structure Input where
  n : ℕ
  arc : Fin n → Fin n → Prop
  start : Fin n

abbrev Edge (n : ℕ) := Fin n × Fin n

def underlying (G : Input) : SimpleGraph (Fin G.n) :=
  SimpleGraph.fromRel G.arc

def Bipartition (G : Input) (c : Fin G.n → Bool) : Prop :=
  ∀ u v, G.arc u v → c u ≠ c v

noncomputable def indegree (G : Input) (v : Fin G.n) : ℕ :=
  (Finset.univ.filter fun u => G.arc u v).card

noncomputable def outdegree (G : Input) (v : Fin G.n) : ℕ :=
  (Finset.univ.filter fun u => G.arc v u).card

def OriginalClass (G : Input) : Prop :=
  Lax68.Planar.IsPlanar (underlying G) ∧
  (∃ c, Bipartition G c) ∧
  ∀ v, indegree G v + outdegree G v ≤ 3

noncomputable def moves (G : Input) (v : Fin G.n) (seen : Finset (Fin G.n)) :
    Finset (Edge G.n) :=
  Finset.univ.filter fun e => e.1 = v ∧ G.arc e.1 e.2 ∧ e.2 ∉ seen

def WinningAfter (G : Input) : ℕ → Fin G.n → Finset (Fin G.n) → Prop
  | 0, _, _ => False
  | rounds + 1, v, seen =>
      ∃ e ∈ moves G v seen, ¬ WinningAfter G rounds e.2 (insert e.2 seen)

def Winning (G : Input) : Prop :=
  WinningAfter G G.n G.start {G.start}

noncomputable def word (G : Input) : Word :=
  List.replicate G.n true ++ [false] ++
    ((List.finRange G.n).map fun v => decide (v = G.start)) ++
    ((List.finRange G.n).flatMap fun u =>
      (List.finRange G.n).map fun v => decide (G.arc u v))

end Lax512824.Geography
