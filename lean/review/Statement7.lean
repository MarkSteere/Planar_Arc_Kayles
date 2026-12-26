import PAK

/-! Claude Fable 5.2, Note 29, section 4.5. Direct formulation of the
paper's promised result. The equivalence below is by definition. -/
namespace PAK.CheckStatement
open Lax434930.PolynomialTime
open Lax434930.PolynomialSpace (PSPACE)
open Lax783278.Encoding (Graph graphWord arcKayles)
open scoped Classical

/-- `k`-degenerate:  the vertices can be ranked so that every vertex has at most `k` neighbours of higher rank. -/
def degenerate (H : Graph) (k : ℕ) : Prop :=
  ∃ rank : Fin H.vertices → ℕ, Function.Injective rank ∧
    ∀ v : Fin H.vertices, (Finset.univ.filter fun u => H.graph.Adj v u ∧ rank v < rank u).card ≤ k

/-- Connected, planar, bipartite, girth at least 10, maximum degree at most 34, degeneracy at most 2. -/
def bounded (H : Graph) : Prop :=
  H.graph.Connected ∧ Lax68.Planar.IsPlanar H.graph ∧ H.graph.IsBipartite ∧
  10 ≤ H.graph.egirth ∧ H.graph.maxDegree ≤ 34 ∧ degenerate H 2

/-- The same with all three bounds attained:  girth 10, maximum degree 34, not 1-degenerate. -/
def exact (H : Graph) : Prop :=
  bounded H ∧ H.graph.egirth = 10 ∧ H.graph.maxDegree = 34 ∧ ¬ degenerate H 1

/-- Hardness with a promise:  every language in PSPACE has a polynomial-time reduction all of whose outputs,
on yes-words and on no-words alike, are words of graphs of the class `C`, and a word is in the language exactly
when its image is the word of a graph of the class on which the player to move wins Arc Kayles. -/
def hardOn (C : Graph → Prop) : Prop :=
  ∀ A : Language, A ∈ PSPACE →
    ∃ f : Word → Word, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
      ∀ w : Word, (∃ H : Graph, graphWord H = f w ∧ C H) ∧
        (w ∈ A ↔ ∃ H : Graph, graphWord H = f w ∧ C H ∧ Lax783278.ArcKayles.Winning H.graph Finset.univ)

/-- Arc Kayles is in PSPACE, and it is PSPACE-hard on both classes. -/
def statement : Prop := arcKayles ∈ PSPACE ∧ hardOn bounded ∧ hardOn exact

example : statement = PAK.Target.promiseStatement := rfl

theorem paper : statement := PAK.Completeness.promise

#print statement
#print axioms paper
end PAK.CheckStatement
