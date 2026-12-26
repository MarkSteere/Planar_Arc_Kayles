import Lax783278.ArcKayles
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat

/-!
---
title: Sprague–Grundy values
type: definition
---
The minimum excluded value of a finite set of natural numbers is the least
natural number outside the set. The Sprague–Grundy value of a position is
the minimum excluded value of the values reachable in one move.
In particular, a terminal position has value zero.
-/

namespace Lax783278.Grundy

open ArcKayles

/-- The least natural number not in the finite set `S`. -/
noncomputable def mex (S : Finset ℕ) : ℕ := sInf {n : ℕ | n ∉ S}

/-- The game value obtained from `rounds` rounds of backward induction.
A position at depth zero has value zero; each further round takes the
minimum excluded value of its immediate successors. -/
noncomputable def valueAfter {V : Type} [DecidableEq V]
    (G : SimpleGraph V) : ℕ → Finset V → ℕ
  | 0, _ => 0
  | rounds + 1, S =>
      mex ((moves G S).image fun e => valueAfter G rounds (remove S e.1 e.2))

/-- The Sprague–Grundy value of the complete game tree. Its depth is at most
the number of surviving vertices, because every move removes two vertices. -/
noncomputable def value {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : ℕ :=
  valueAfter G S.card S

end Lax783278.Grundy
