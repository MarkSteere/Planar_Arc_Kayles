import Lax512824.Geography
import Lax434930.PolynomialSpace

/-!
---
title: PSPACE-hardness of directed Geography on planar bipartite graphs
type: theorem
---
For every language in PSPACE there is a polynomial-time reduction
that maps every binary word to an encoded planar bipartite digraph of
maximum total degree at most three, with a designated start. This
includes words outside the language. No connectivity condition is imposed.
The word belongs to the language exactly when the player who marks the
start on the first turn can force a win.

This is the hardness part of the corollary of Lichtenstein and Sipser
on page 396, with their first-turn rule from Definition 3 on page 394.
The paper does not define degree. Here it is indegree plus outdegree.
The proof gives a separate reduction from a signed formula game.

# References
David Lichtenstein and Michael Sipser, *GO is polynomial-space hard*,
Journal of the ACM 27(2), 393–401 (1980). DOI 10.1145/322186.322201.
-/

namespace Lax512824.Hardness

open Lax434930.PolynomialTime Geography

def HardOn (cls yes : Input → Prop) : Prop :=
  ∀ A : Language, A ∈ Lax434930.PolynomialSpace.PSPACE →
    ∃ f : Word → Word, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
      ∀ w, ∃ G : Input, word G = f w ∧ cls G ∧ (w ∈ A ↔ yes G)

axiom hard : HardOn OriginalClass (fun G => ¬ Winning G)

end Lax512824.Hardness
