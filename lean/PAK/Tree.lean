import PAK.Rows
import PAK.Transfer

/-! The tree lemma on the original vertex labels of page 11. -/
namespace PAK.Tree
open Data Lax783278.ArcKayles Lax783278.Grundy

def graph (r : Row) : SimpleGraph ℕ := SimpleGraph.fromRel r.link
def full (r : Row) := Finset.range r.n
noncomputable def sg (r : Row) (s : Finset ℕ) := value (graph r) s

/-- Walks confined to the surviving vertices. -/
inductive Reach (r : Row) (s : Finset ℕ) : ℕ → Prop
  | root (h : r.x ∈ s) : Reach r s r.x
  | step {u v : ℕ} (p : Reach r s u) (a : (graph r).Adj u v) (h : v ∈ s) : Reach r s v

def IsComponent (r : Row) (s d : Finset ℕ) : Prop :=
  r.x ∈ s ∧ ∀ v, v ∈ d ↔ Reach r s v

/-- Least family from the two closure rules, page 4. -/
inductive Family (r : Row) : Finset ℕ → Prop
  | firstEdge {u v d} (e : (u,v) ∈ moves (graph r) (full r))
      (c : IsComponent r (remove (full r) u v) d) : Family r d
  | firstMark {y d} (m : some y ∈ r.ys) (c : IsComponent r ((full r).erase y) d) :
      Family r d
  | next {s u v d} (a : Family r s) (e : (u,v) ∈ moves (graph r) s)
      (low : sg r s ^^^ sg r (remove s u v) < 4) (c : IsComponent r (remove s u v) d) :
      Family r d

abbrev Remnant (h q : ℕ) := Family (row h q)

def bits (m : ℕ) : Finset ℕ := (Finset.range 43).filter fun i => m.testBit i

@[simp] theorem mem_bits {i m : ℕ} : i ∈ bits m ↔ i < 43 ∧ m.testBit i := by
  simp [bits]

theorem bits_and (a b : ℕ) : bits (a &&& b) = bits a ∩ bits b := by
  ext i
  simp [Nat.testBit_and, and_assoc]
  grind

end PAK.Tree
