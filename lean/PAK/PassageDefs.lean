import PAK.Winner
import Mathlib.Combinatorics.SimpleGraph.Paths
/-! The two kinds of posts carry opposite phases at a given site. -/
namespace PAK.Passage
open PAK.Construction

def IsPost {n : ℕ} (x : Vertex n) : Prop := (∃ i, x = A i) ∨ (∃ i, x = B i)

def phase {n : ℕ} (c : Fin n → Bool) : Vertex n → Bool
  | .inl i => c i
  | .inr (.inl i) => !(c i)
  | _ => false

end PAK.Passage
