import PAK.Subdivide
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Sum

/-! The external edges only. The temporary bases used to place the sites are absent. -/
namespace PAK.External
open Lax366914.Geography

abbrev Post (n : ℕ) := Fin n ⊕ Fin n

def graph (D : Input) : SimpleGraph (Post D.n) where
  Adj
    | .inl i, .inr j => D.arc j i
    | .inr i, .inl j => D.arc i j
    | _, _ => False
  symm := by constructor; rintro (i|i) (j|j) h <;> exact h
  loopless := by constructor; rintro (i|i) h <;> exact h

def Ranked {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ r : V → ℕ, Function.Injective r ∧
    ∀ x y z, G.Adj x y → G.Adj x z → r x < r y → r x < r z → y = z

end PAK.External
