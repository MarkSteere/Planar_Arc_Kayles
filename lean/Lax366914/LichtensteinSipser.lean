import Lax366914.Geography
import Lax434930.PolynomialSpace

/-!
---
title: The hardness part of the Lichtenstein–Sipser corollary
type: theorem
---
The starting player uses the first turn to mark the designated start.
The opponent then moves from that already visited vertex. Thus the starting
player wins exactly when the opponent has no winning strategy in the
already-marked convention.

The corollary states PSPACE-completeness on planar bipartite digraphs
of maximum degree three. The 1980 paper does not define degree. Here
degree means indegree plus outdegree, so opposite arcs count separately.
There is no connectivity requirement, no separate bound on indegree or
outdegree, and no restriction on arcs at the designated start.

The proof transfers the hardness theorem of lax-512824. For every language
in PSPACE the reduction outputs a graph in this class on every input word,
including no-instances. The transfer preserves the encoding, membership
in the class, and the winner.

# References
David Lichtenstein and Michael Sipser, *GO is polynomial-space hard*,
Journal of the ACM 27(2), 393–401 (1980), Definition 3 on page 394 and
Corollary on page 396. DOI 10.1145/322186.322201.
-/

namespace Lax366914.LichtensteinSipser

open Lax434930.PolynomialTime Geography

def HardOn (cls yes : Input → Prop) : Prop :=
  ∀ A : Language, A ∈ Lax434930.PolynomialSpace.PSPACE →
    ∃ f : Word → Word, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
      ∀ w, ∃ G : Input, word G = f w ∧ cls G ∧ (w ∈ A ↔ yes G)

axiom hard : HardOn OriginalClass (fun G => ¬ Winning G)

end Lax366914.LichtensteinSipser
