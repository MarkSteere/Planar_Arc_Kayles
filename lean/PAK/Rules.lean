import PAK.Board
import PAK.Exits

/-! Local hypotheses for a collection of regular cores. All assertions concern
post sets, detached components, or the value of the forest with posts deleted.
There is no hypothesis about the winning player or value of a full core. -/
namespace PAK.Board
open Lax366914
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical
variable {D : Geography.Input} {V : Type} [DecidableEq V] (L : Board D V)
  (R : Finset V → Prop)

/-- A regular core plus arbitrary independent pieces containing no post. -/
def After (S : Finset V) : Prop :=
  ∃ C T, R C ∧ L.Separate C T ∧ S = C ∪ T

/-- A legal edge is one of the four physical kinds, with either orientation. -/
def Shape (S : Finset V) (e : V × V) : Prop :=
  let T := remove S e.1 e.2
  (∃ i j, i ∈ L.B S ∧ j ∈ L.A S ∧ D.arc i j ∧ T = remove S (L.b i) (L.a j)) ∨
  (∃ i x, i ∈ L.B S ∧ x ∈ L.P S ∧ L.graph.Adj (L.b i) x ∧ T = remove S (L.b i) x) ∨
  (∃ i x, i ∈ L.A S ∧ x ∈ L.P S ∧ L.graph.Adj (L.a i) x ∧ T = remove S (L.a i) x) ∨
  e ∈ moves L.graph (L.P S)

/-- A reply must end in a regular core with pieces. Only its change
in the forest value is prescribed. -/
def Reply (S T : Finset V) : Prop :=
  ∃ e ∈ moves L.graph T, let U := remove T e.1 e.2
    L.After R U ∧
    L.forest S ^^^ L.forest U = (L.g S ^^^ L.g U) ^^^ (L.H S ^^^ L.H U)

structure Rules : Prop where
  degree : ∀ i, Geography.outdegree D i ≤ 2
  unique : ∀ {S}, R S → Posts.Unique (L.A S) (L.B S)
  small : ∀ {S}, R S → L.forest S < 16
  balanced : ∀ {S}, R S → L.A S ⊆ L.B S → L.forest S = 0
  classify : ∀ {S e}, R S → e ∈ moves L.graph S → L.Shape S e
  follow : ∀ {S e}, R S → e ∈ Posts.choices D (L.A S) (L.B S) →
    L.After R (remove S (L.b e.1) (L.a e.2))
  low : ∀ {S e}, R S → e ∈ moves L.graph (L.P S) →
    L.forest S ^^^ value L.graph (remove (L.P S) e.1 e.2) < 4 →
    L.After R (remove S e.1 e.2)
  supply : ∀ {S i}, R S → i ∈ L.A S → i ∉ L.B S →
    ∀ q : ℕ, q < 16 → q / 4 ≠ L.label i / 4 →
    ∃ x ∈ L.P S, L.graph.Adj (L.a i) x ∧ L.forest S ^^^ value L.graph ((L.P S).erase x) = q
  intoA : ∀ {S i j}, R S → i ∈ L.B S → j ∈ L.A S → j ∉ L.B S → D.arc i j →
    L.After R (remove S (L.b i) (L.a j))
  exit : ∀ {S i x}, R S → i ∈ L.B S → x ∈ L.P S → L.graph.Adj (L.b i) x →
    L.After R (remove S (L.b i) x) ∧
    let d := L.forest S ^^^ value L.graph ((L.P S).erase x)
    d = 3 ∨ Exits.U (L.label i) d
  entry : ∀ {S i x}, R S → i ∈ L.A S → i ∉ L.B S → x ∈ L.P S → L.graph.Adj (L.a i) x →
    L.After R (remove S (L.a i) x) ∧
    L.forest S ^^^ value L.graph ((L.P S).erase x) ≠ L.label i
  early : ∀ {S i j}, R S → i ∈ L.B S → i ∈ L.A S → j ∈ L.A S → j ∈ L.B S → D.arc i j →
    L.Reply R S (remove S (L.b i) (L.a j))
  both : ∀ {S i x}, R S → i ∈ L.A S → i ∈ L.B S → x ∈ L.P S → L.graph.Adj (L.a i) x →
    L.Reply R S (remove S (L.a i) x)
  internalHigh : ∀ {S e}, R S → e ∈ moves L.graph (L.P S) →
    4 ≤ L.forest S ^^^ value L.graph (remove (L.P S) e.1 e.2) →
    L.Reply R S (remove S e.1 e.2)

variable {L R} {S T : Finset V}

theorem after_unique (r : L.Rules R) (h : L.After R S) : Posts.Unique (L.A S) (L.B S) := by
  obtain ⟨C, T, hc, ⟨_, _, ht⟩, rfl⟩ := h
  have a : L.A (C ∪ T) = L.A C := by
    ext k
    have h : L.a k ∉ T := fun h => (ht _ h k).1 rfl
    simp [h]
  have b : L.B (C ∪ T) = L.B C := by
    ext k
    have h : L.b k ∉ T := fun h => (ht _ h k).2 rfl
    simp [h]
  rw [a, b]
  exact r.unique hc

theorem low_change (r : L.Rules R) (hs : R S) (ht : L.After R T) :
    L.g S ^^^ L.g T < 4 := by
  have a : L.g S ≤ 2 := Posts.bound D (r.unique hs) r.degree
  have b : L.g T ≤ 2 := Posts.bound D (after_unique r ht) r.degree
  exact Nat.xor_lt_two_pow (n := 2) (by omega) (by omega)

theorem delta (L : Board D V) (S T : Finset V) :
    L.F S ^^^ L.F T =
      (L.forest S ^^^ L.forest T) ^^^ ((L.H S ^^^ L.H T) ^^^ (L.g S ^^^ L.g T)) := by
  simp only [F, Nat.xor_assoc, Nat.xor_left_comm, Nat.xor_comm]

end PAK.Board
