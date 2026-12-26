import Lax68.Planar
import Lax783278.Grundy
import Lax434930.PolynomialTime
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

/-!
---
title: Directed vertex Geography and its binary encoding
type: definition
---
A finite digraph has a designated start. An arc is an ordered pair, so the
two directions between two vertices are separate choices. The token starts
at the already visited start vertex. A move takes it along an outgoing arc
to an unvisited vertex and marks that vertex visited. A player with no move
loses. Each turn marks a new vertex, so $n$ rounds suffice to evaluate the
whole game. The tree records the arc chosen on each branch.

The underlying simple graph forgets directions. A bipartition assigns
different colors to the endpoints of each arc. The original class requires
planarity, bipartiteness and total degree at most three. The source class in
Proposition 2 additionally requires weak connectivity, indegree and
outdegree at most two, no entrance to the start, and at least one exit
there. Opposite arcs count twice towards total degree.

The encoding begins with $1^n0$. The next $n$ bits have a single one at
the designated start. The remaining $n^2$ bits give the directed
adjacency matrix in row order, with a row for each tail. Vertex labels
run from $0$ to $n-1$.
-/

namespace Lax366914.Geography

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

def Valid (G : Input) : Prop :=
  OriginalClass G ∧
  (underlying G).Connected ∧
  (∀ v, indegree G v ≤ 2 ∧ outdegree G v ≤ 2) ∧
  indegree G G.start = 0 ∧ 1 ≤ outdegree G G.start

noncomputable def moves (G : Input) (v : Fin G.n) (seen : Finset (Fin G.n)) :
    Finset (Edge G.n) :=
  Finset.univ.filter fun e => e.1 = v ∧ G.arc e.1 e.2 ∧ e.2 ∉ seen

def WinningAfter (G : Input) : ℕ → Fin G.n → Finset (Fin G.n) → Prop
  | 0, _, _ => False
  | rounds + 1, v, seen =>
      ∃ e ∈ moves G v seen, ¬ WinningAfter G rounds e.2 (insert e.2 seen)

def Winning (G : Input) : Prop :=
  WinningAfter G G.n G.start {G.start}

/-- Every outgoing branch carries its chosen arc. The children are indexed
by legal moves, so no arbitrary ordering of siblings enters tree equality. -/
inductive Tree (n : ℕ) where
  | leaf
  | node (moves : Finset (Edge n)) (child : (e : Edge n) → e ∈ moves → Tree n)

/-- A terminal node is always a leaf, regardless of unused rounds. -/
def Tree.branch {n : ℕ} (moves : Finset (Edge n)) (child : Edge n → Tree n) : Tree n :=
  if moves = ∅ then .leaf else .node moves (fun e _ => child e)

noncomputable def treeAfter (G : Input) : ℕ → Fin G.n → Finset (Fin G.n) → Tree G.n
  | 0, _, _ => .leaf
  | rounds + 1, v, seen =>
      Tree.branch (moves G v seen) fun e => treeAfter G rounds e.2 (insert e.2 seen)

noncomputable def tree (G : Input) : Tree G.n :=
  treeAfter G G.n G.start {G.start}

/-- At each branching node take the mex of all child values. -/
noncomputable def Tree.value {n : ℕ} : Tree n → ℕ :=
  Tree.rec (motive := fun _ => ℕ) 0 (fun labels _ childValues =>
    Lax783278.Grundy.mex (labels.attach.image fun e => childValues e.val e.property))

noncomputable def value (G : Input) : ℕ :=
  Tree.value (tree G)

noncomputable def word (G : Input) : Word :=
  List.replicate G.n true ++ [false] ++
    ((List.finRange G.n).map fun v => decide (v = G.start)) ++
    ((List.finRange G.n).flatMap fun u =>
      (List.finRange G.n).map fun v => decide (G.arc u v))

end Lax366914.Geography
