import PAK.LocalPlan
/-! A fixed set of three candidate names per source vertex. -/
namespace PAK.Keys
open Lax366914.Geography PAK.LocalPlan
open scoped Classical
abbrev Key (n : ℕ) := Fin n × Fin 3
variable (D : Input)
def double (j : Fin D.n) : Prop := ∃ i, Pick D i j
def splitting : Prop := ∃ j, double D j
def sinkAt (j : Fin D.n) : Prop := (¬ ∃ i, D.arc j i) ∧ ∀ k, k < j → ∃ i, D.arc k i
def extra (j : Fin D.n) : Prop := double D j ∨ (¬ splitting D ∧ sinkAt D j)
def present (x : Key D.n) : Prop := x.2 = 0 ∨ extra D x.1
def step (x y : Key D.n) : Prop :=
  (x.2 = 0 ∧ y.2 = 0 ∧ D.arc x.1 y.1 ∧ ¬ Pick D x.1 y.1) ∨
  (x.2 = 0 ∧ y.2 = 1 ∧ (Pick D x.1 y.1 ∨ (¬ splitting D ∧ x.1 = y.1))) ∨
  (x.2 = 1 ∧ y.2 = 2 ∧ x.1 = y.1) ∨
  (x.2 = 2 ∧ x.1 = y.1 ∧ ((splitting D ∧ y.2 = 0) ∨ (¬ splitting D ∧ y.2 = 1)))
noncomputable def tone (c : Fin D.n → Bool) (x : Key D.n) : Bool :=
  if (splitting D ∧ x.2 = 2) ∨ (¬ splitting D ∧ x.2 = 1) then !(c x.1) else c x.1
def start : Key D.n := (D.start,0)
structure Layout (G : Input) where
  atKey : Key D.n → Fin G.n
  init : atKey (start D) = G.start
  inj : ∀ x y, present D x → present D y → atKey x = atKey y → x = y
  onto : ∀ j, ∃ x, present D x ∧ atKey x = j
  edges : ∀ x y, present D x → present D y → (step D x y ↔ G.arc (atKey x) (atKey y))
end PAK.Keys
