import PAK.Identity
import PAK.Copies
import Mathlib.Data.Fintype.Sum

/-! The v2.1.1 graph. Ambient slots simplify the labeling of vertices. The
actual board is the induced graph on live, with no padding vertices in play. -/
namespace PAK.Construction
open Lax366914 PAK.Data
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

abbrev Slot (n : ℕ) := Fin n × Fin 38 × Fin 43
abbrev Vertex (n : ℕ) := Fin n ⊕ Fin n ⊕ Slot n

variable {n : ℕ}

def A (i : Fin n) : Vertex n := .inl i
def B (i : Fin n) : Vertex n := .inr (.inl i)
def limb (i : Fin n) (k : Fin 38) (v : Fin 43) : Vertex n := .inr (.inr (i, k, v))
def lab (c : Fin n → Bool) (i : Fin n) : ℕ := if c i then 4 else 8

theorem label_cases (c : Fin n → Bool) (i : Fin n) : lab c i = 4 ∨ lab c i = 8 := by
  unfold lab; split <;> simp

variable (D : Geography.Input) (c : Fin D.n → Bool)

/-- One orientation per generated edge. A shared copy has three exit
spokes, while a private exit uses only x, even for index 3. -/
inductive Wire : Vertex D.n → Vertex D.n → Prop
  | route (i j : Fin D.n) (arc : D.arc i j) : Wire (B i) (A j)
  | entrance (i : Fin D.n) (k : Fin 38) (v : Fin 43) (hk : k.val < 32)
      (mark : v.val = (copy (lab c i) k).x) : Wire (A i) (limb i k v)
  | exit (i : Fin D.n) (k : Fin 38) (v : Fin 43)
      (mark : (24 ≤ k.val ∧ k.val < 32 ∧ some v.val ∈ (copy (lab c i) k).ys) ∨
              (32 ≤ k.val ∧ v.val = (copy (lab c i) k).x)) :
      Wire (B i) (limb i k v)
  | tree (i : Fin D.n) (k : Fin 38) (u v : Fin 43)
      (parent : (copy (lab c i) k).link u.val v.val) :
      Wire (limb i k u) (limb i k v)

def graph : SimpleGraph (Vertex D.n) := SimpleGraph.fromRel (Wire D c)

def present : Vertex D.n → Prop
  | .inl i => i ≠ D.start
  | .inr (.inl _) => True
  | .inr (.inr (i, k, v)) =>
    (i ≠ D.start ∨ 24 ≤ k.val) ∧ v.val < (copy (lab c i) k).n

noncomputable def live : Finset (Vertex D.n) := Finset.univ.filter (present D c)

variable (hc : Geography.Bipartition D c)

def layout (hc : Geography.Bipartition D c) : Board D (Vertex D.n) where
  graph := graph D c
  a := A
  b := B
  injA := fun _ _ h => Sum.inl.inj h
  injB := fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
  apart := by intros; simp [A, B]
  route := fun i j h => ⟨by simp [A, B], .inl (.route i j h)⟩
  label := lab c
  labels := label_cases c
  opposite := by
    intro i j h
    have ne := hc i j h
    unfold lab
    cases h₁ : c i <;> cases h₂ : c j <;> simp_all

theorem entrances : (layout D c hc).A (live D c) = Finset.univ.erase D.start := by
  ext i
  rw [Board.mem_A]
  simp [layout, live, present, A]

theorem exits : (layout D c hc).B (live D c) = Finset.univ := by
  ext i
  rw [Board.mem_B]
  simp [layout, live, present, B]

theorem no_post (i : Fin D.n) (k : Fin 38) (v : Fin 43) :
    (layout D c hc).Outside (limb i k v) := by
  intro j
  simp [layout, limb, A, B]

theorem initial_unique :
    Posts.Unique ((layout D c hc).A (live D c)) ((layout D c hc).B (live D c)) := by
  rw [entrances, exits]
  simp [Posts.Unique]

private theorem forward {S : Finset (Vertex D.n)} {u v : Vertex D.n}
    (hu : u ∈ S) (hv : v ∈ S) (hadj : (graph D c).Adj u v) (hw : Wire D c u v) :
    (layout D c hc).Shape S (u,v) := by
  let L := layout D c hc
  have forest {i : Fin D.n} {k : Fin 38} {w : Fin 43} (h : limb i k w ∈ S) :
      limb i k w ∈ L.P S := L.mem_P.mpr ⟨h, no_post D c hc i k w⟩
  cases hw with
  | route i j harc =>
    exact .inl ⟨i, j, L.mem_B.mpr hu, L.mem_A.mpr hv, harc, rfl⟩
  | entrance i k w _ _ =>
    exact .inr (.inr (.inl ⟨i, _, L.mem_A.mpr hu, forest hv, hadj, rfl⟩))
  | exit i k w _ =>
    exact .inr (.inl ⟨i, _, L.mem_B.mpr hu, forest hv, hadj, rfl⟩)
  | tree i k w z _ =>
    exact .inr (.inr (.inr ((mem_moves _).mpr ⟨forest hu, forest hv, hadj⟩)))

/-- Every edge of every position in the concrete construction is covered by
the four cases in the conditional value proof. -/
theorem classify {S : Finset (Vertex D.n)} {e : Vertex D.n × Vertex D.n}
    (he : e ∈ moves (graph D c) S) : (layout D c hc).Shape S e := by
  rcases e with ⟨u, v⟩
  obtain ⟨hu, hv, adj⟩ := (mem_moves _).mp he
  rcases adj.2 with a | a
  · exact forward D c hc hu hv adj a
  · have flip : remove S u v = remove S v u := by
      ext z
      simp only [remove, Finset.mem_erase]
      grind
    rcases forward D c hc hv hu adj.symm a with ⟨i,j,h,k,p,q⟩ |
      ⟨i,x,h,k,p,q⟩ | ⟨i,x,h,k,p,q⟩ | f
    · exact .inl ⟨i,j,h,k,p,flip.trans q⟩
    · exact .inr (.inl ⟨i,x,h,k,p,flip.trans q⟩)
    · exact .inr (.inr (.inl ⟨i,x,h,k,p,flip.trans q⟩))
    · obtain ⟨y,z,_⟩ := (mem_moves _).mp f
      exact .inr (.inr (.inr ((mem_moves _).mpr ⟨z, y, adj⟩)))

/-- The remaining assumptions are the local rules and initial regularity. -/
theorem sameWinner {R : Finset (Vertex D.n) → Prop}
    (rules : (layout D c hc).Rules R) (start : R (live D c)) :
    value (graph D c) (live D c) = Geography.value D ∧
    (Winning (graph D c) (live D c) ↔ Geography.Winning D) :=
  Board.initial rules start (entrances D c hc) (exits D c hc)

end PAK.Construction
