import Lax366914.NodeKayles
import Lax783278.Encoding
import Lax68.Planar
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
---
title: Graph restrictions and the decision problem
type: definition
---
Inputs use the binary graph encoding of Lax 783278, including isolated
vertices. We require a connected planar graph, degree at most 311 at
every vertex, and a deletion order with at most three remaining neighbors
at each step. Planarity is the geometric predicate of Lax 68.

The yes-instances are exactly the encodings of eligible graphs on which
the first player wins under the ordinary Node Kayles move rule. There
is no game value in this definition.
-/

namespace Lax366914.Target

open scoped Classical
open Lax783278.Encoding Lax434930.PolynomialTime

variable {V : Type} [Fintype V]

def DegreeAtMost (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ v : V, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ k

/-- Increasing ranks give the order of deletion. -/
def ThreeDegenerate (G : SimpleGraph V) : Prop :=
  ∃ rank : V → ℕ, Function.Injective rank ∧
    ∀ v : V, (Finset.univ.filter (fun u => G.Adj v u ∧ rank v < rank u)).card ≤ 3

def Eligible (G : SimpleGraph V) : Prop :=
  G.Connected ∧ Lax68.Planar.IsPlanar G ∧ DegreeAtMost G 311 ∧ ThreeDegenerate G

def language : Language :=
  {w | ∃ H : Graph, graphWord H = w ∧ Eligible H.graph ∧
    NodeKayles.Winning H.graph Finset.univ}

end Lax366914.Target
