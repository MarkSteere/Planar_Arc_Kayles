import Lax366914.SourceProblem
import Mathlib.Tactic.DeriveFintype

/-! Proposition 2. Intermediate labels for the source transformation.
The one extra leaf, the two vertices of a fork and the individual copies
of a split sink are kept separate from all original vertices. -/

namespace Lax366914Proofs.OneExit

open Lax366914.Geography
open scoped Classical

variable (G : Input)

inductive Label (G : Input) where
  | start
  | x
  | y
  | old (v : Fin G.n)
  | leaf (u v : Fin G.n)
deriving DecidableEq, Fintype

def step (u v : Fin G.n) : Prop := G.arc u v ∧ v ≠ G.start

def reach (v : Fin G.n) : Prop := Relation.ReflTransGen (step G) G.start v

def retained (u v : Fin G.n) : Prop := reach G u ∧ step G u v

noncomputable def pred (v : Fin G.n) : Finset (Fin G.n) :=
  Finset.univ.filter (fun u => retained G u v)

noncomputable def exits : Finset (Fin G.n) :=
  Finset.univ.filter (step G G.start)

def splitSink (v : Fin G.n) : Prop := (pred G v).card = 3

def fork : Prop := (exits G).card = 3

def divert (v : Fin G.n) : Prop :=
  fork G ∧ ∃ b : Fin G.n, step G G.start b ∧ b < v

def live : Label G → Prop
  | .start => True
  | .x | .y => fork G
  | .old v => reach G v ∧ ¬ splitSink G v
  | .leaf u v => retained G u v ∧ splitSink G v

noncomputable def dest (u v : Fin G.n) : Label G :=
  if splitSink G v then .leaf u v else .old v

noncomputable def src (u v : Fin G.n) : Label G :=
  if u = G.start ∧ divert G v then .y else .old u

def edge (a b : Label G) : Prop :=
  (a = .start ∧ b = .old G.start) ∨
  (fork G ∧ ((a = .old G.start ∧ b = .x) ∨ (a = .x ∧ b = .y))) ∨
  ∃ u v, retained G u v ∧ a = src G u v ∧ b = dest G u v

end Lax366914Proofs.OneExit
