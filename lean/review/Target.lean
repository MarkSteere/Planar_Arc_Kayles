import Lax68.Planar
import Lax434930.PolynomialSpace
import Lax783278.Encoding
import Lax366914.Geography
import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Proposed statement for Planar Bipartite Arc Kayles, v2.1.1

Use the full Lax concept modules, outside the standalone checkpoint.
This file defines propositions. It supplies no proofs.

The two registered results intended for the proof are
`Lax366914.SourceProblem.oneExit` and `Lax783278.Completeness.membership`.
Neither is assumed in the statement.
-/

namespace PAK.Target

open scoped Classical
open Lax434930.PolynomialTime
open Lax434930.PolynomialSpace (PSPACE)
open Lax783278.Encoding (Graph graphWord arcKayles)
open Lax366914.Geography (Input Valid outdegree word Winning)

/-- A deletion order with at most k later neighbors at each vertex. -/
def Degenerate {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ rank : V → ℕ, Function.Injective rank ∧
    ∀ v : V, (Finset.univ.filter fun u => G.Adj v u ∧ rank v < rank u).card ≤ k

/-- Extended girth is infinite on forests, so these meet the lower bound. -/
def Bounded (H : Graph) : Prop :=
  H.graph.Connected ∧
  Lax68.Planar.IsPlanar H.graph ∧
  H.graph.IsBipartite ∧
  10 ≤ H.graph.egirth ∧
  H.graph.maxDegree ≤ 34 ∧
  Degenerate H.graph 2

/-- All three bounds attained simultaneously. -/
def Exact (H : Graph) : Prop :=
  Bounded H ∧ H.graph.egirth = 10 ∧ H.graph.maxDegree = 34 ∧
  ¬ Degenerate H.graph 1

/-- Words representing graphs in the given class. -/
def codes (C : Graph → Prop) : Language :=
  {w | ∃ H : Graph, graphWord H = w ∧ C H}

/-- The yes-language, including only correctly encoded, eligible inputs. -/
def winners (C : Graph → Prop) : Language :=
  {w | ∃ H : Graph, graphWord H = w ∧ C H ∧
    Lax783278.ArcKayles.Winning H.graph Finset.univ}

/-- Every output, even on a no-instance, lies in the required graph class. -/
def HardOn (C : Graph → Prop) : Prop :=
  ∀ A : Language, A ∈ PSPACE →
    ∃ f : Word → Word, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
      ∀ w : Word, f w ∈ codes C ∧ (w ∈ A ↔ f w ∈ winners C)

/-- Proposed full statement, including rejection of out-of-class inputs. -/
def mainStatement : Prop :=
  (winners Bounded ∈ PSPACE ∧ HardOn Bounded) ∧
  (winners Exact ∈ PSPACE ∧ HardOn Exact)

/-- Intermediate result with the promise convention of Node Kayles. -/
def promiseStatement : Prop :=
  arcKayles ∈ PSPACE ∧ HardOn Bounded ∧ HardOn Exact

/-- Target for the construction before composing with the Geography theorem.
The exact output also meets the bounded class requirements. -/
def reductionStatement : Prop :=
  ∃ f : Word → Word, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
    ∀ G : Input, Valid G → outdegree G G.start = 1 →
      ∃ H : Graph, graphWord H = f (word G) ∧ Exact H ∧
        (Winning G ↔ Lax783278.ArcKayles.Winning H.graph Finset.univ)

end PAK.Target
