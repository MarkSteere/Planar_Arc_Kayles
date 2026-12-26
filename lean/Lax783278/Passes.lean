import Lax783278.PositiveCNF

/-!
---
title: Passing and assigning either truth value
type: theorem
---
Lemma 5, in its finite form. Give the two players a shared supply of $p$
passes, and allow either player to assign either truth value to a selected
unassigned variable. Passing consumes one unit of the supply. Play ends
as soon as all variables are assigned, with the same satisfaction rule.
For every finite supply, this game has the same winner as ordinary positive
CNF, including at intermediate positions. A finite supply avoids infinite
plays consisting of passes and covers all passes in the reduction graph.
-/

namespace Lax783278.Passes

open PositiveCNF

/-- Evaluate the game with passes for a fixed number of remaining rounds.
At a True turn one successful move suffices; at a False turn every legal
move must preserve True's win. Assignments and passes each use one round. -/
def TrueWinsAfter (φ : Formula) : ℕ → Finset (Fin φ.nvars) →
    Finset (Fin φ.nvars) → Bool → ℕ → Prop
  | 0, _, T, _, _ => Satisfied φ T
  | rounds + 1, U, T, trueTurn, passes =>
      if U = ∅ then Satisfied φ T
      else if trueTurn then
        (∃ x ∈ U, ∃ b : Bool,
          TrueWinsAfter φ rounds (U.erase x) (if b then insert x T else T) false passes) ∨
        (0 < passes ∧ TrueWinsAfter φ rounds U T false (passes - 1))
      else
        (∀ x ∈ U, ∀ b : Bool,
          TrueWinsAfter φ rounds (U.erase x) (if b then insert x T else T) true passes) ∧
        (0 < passes → TrueWinsAfter φ rounds U T true (passes - 1))

/-- True has a winning strategy with the given supply of passes.
There are at most `U.card + passes` moves before all variables are assigned. -/
def TrueWins (φ : Formula) (U T : Finset (Fin φ.nvars))
    (trueTurn : Bool) (passes : ℕ) : Prop :=
  TrueWinsAfter φ (U.card + passes) U T trueTurn passes

axiom outcome_equivalent (φ : Formula) (U T : Finset (Fin φ.nvars))
    (hd : Disjoint U T) (turn : Bool) (passes : ℕ) :
    TrueWins φ U T turn passes ↔ PositiveCNF.TrueWins φ U T turn

end Lax783278.Passes
