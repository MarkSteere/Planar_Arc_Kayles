import Lax366914.Geography
import Lax366914.LichtensteinSipser
import Lax434930.PolynomialSpace

/-!
---
title: Restricted directed vertex Geography
type: proposition
---
Proposition 2. With the start already visited and the first turn choosing
an arc, determining the winner is PSPACE-complete on weakly connected
planar bipartite digraphs of total degree at most three, indegree and
outdegree at most two, no entrance to the start, and at least one exit
from the start. PSPACE-hardness holds even with just one such exit.

Membership covers all encoded Geography inputs. For hardness, every
output of the polynomial-time reduction must satisfy the one-exit
restriction as well as all the other conditions. Dropping the one-exit
condition then gives hardness for the full class in Proposition 2.
-/

namespace Lax366914.SourceProblem

open Lax434930.PolynomialTime Geography LichtensteinSipser

def allWins : Language :=
  {w | ∃ G : Input, word G = w ∧ Winning G}

axiom membership : allWins ∈ Lax434930.PolynomialSpace.PSPACE

axiom oneExit : HardOn (fun G => Valid G ∧ outdegree G G.start = 1) Winning

end Lax366914.SourceProblem
