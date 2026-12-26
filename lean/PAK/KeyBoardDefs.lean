import PAK.Key

/-! Board descriptors. An absent source key contributes no live cell. -/
namespace PAK.Keys
open Lax366914.Geography PAK.Data
open scoped Classical
abbrev Cell (n : ℕ) := Key n ⊕ Key n ⊕ (Key n × Fin 38 × Fin 43)

def label (t : Bool) : ℕ := if t then 4 else 8

variable (D : Input) (c : Fin D.n → Bool)

def live : Cell D.n → Prop
  | .inl i => present D i ∧ i ≠ start D
  | .inr (.inl i) => present D i
  | .inr (.inr (i,k,v)) => present D i ∧ (i ≠ start D ∨ 24 ≤ k.val) ∧
      v.val < (copy (label (tone D c i)) k).n

def arc : Cell D.n → Cell D.n → Prop
  | .inr (.inl i), .inl j => step D i j
  | .inl i, .inr (.inr (j,k,v)) =>
      i = j ∧ k.val < 32 ∧ v.val = (copy (label (tone D c i)) k).x
  | .inr (.inl i), .inr (.inr (j,k,v)) =>
      i = j ∧ ((24 ≤ k.val ∧ k.val < 32 ∧ some v.val ∈ (copy (label (tone D c i)) k).ys) ∨
      (32 ≤ k.val ∧ v.val = (copy (label (tone D c i)) k).x))
  | .inr (.inr (i,k,u)), .inr (.inr (j,l,v)) =>
      i = j ∧ k = l ∧ (copy (label (tone D c i)) k).link u.val v.val
  | _,_ => False

def graph : SimpleGraph (Cell D.n) := SimpleGraph.fromRel (arc D c)
end PAK.Keys
