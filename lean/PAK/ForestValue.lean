import PAK.Physical

/-!
# Forest value on the physical board

After both kinds of posts have been removed there are no edges between
copies. The formula works for all surviving sets, including a set with
detached pieces in the middle of a reply.
-/
namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

local instance : Std.Associative Nat.xor := ⟨Nat.xor_assoc⟩
local instance : Std.Commutative Nat.xor := ⟨Nat.xor_comm⟩

variable {I : Type} [Fintype I]

def total (f : I → ℕ) : ℕ := Finset.univ.fold Nat.xor 0 f

theorem total_zero (f : I → ℕ) (h : ∀ i, f i = 0) : total f = 0 := by
  have aux (s : Finset I) : s.fold Nat.xor 0 f = 0 := by
    induction s using Finset.induction_on with
    | empty => exact Finset.fold_empty
    | insert i s hi ih => rw [Finset.fold_insert hi, h, ih]; rfl
  exact aux _

theorem total_small (f : I → ℕ) (h : ∀ i, f i < 16) : total f < 16 := by
  have aux (s : Finset I) : s.fold Nat.xor 0 f < 16 := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.fold_empty]; decide
    | insert i s hi ih =>
      rw [Finset.fold_insert hi]
      exact Nat.xor_lt_two_pow (n := 4) (h i) ih
  exact aux _

/-- When one summand changes the change of the total is local. -/
theorem total_change (f g : I → ℕ) (i : I) (eq : ∀ j, j ≠ i → f j = g j) :
    total f ^^^ total g = f i ^^^ g i := by
  let U := (Finset.univ : Finset I).erase i
  have same : U.fold Nat.xor 0 f = U.fold Nat.xor 0 g :=
    Finset.fold_congr fun j hj => eq j (Finset.mem_erase.mp hj).1
  have split (p : I → ℕ) : total p = p i ^^^ U.fold Nat.xor 0 p := by
    have a := Finset.fold_insert (op := Nat.xor) (b := 0) (f := p)
      (Finset.notMem_erase i Finset.univ)
    rw [Finset.insert_erase (Finset.mem_univ _)] at a
    exact a
  rw [split f, split g, same, Nat.xor_assoc, Nat.xor_left_comm (U.fold Nat.xor 0 g),
    Nat.xor_self, Nat.xor_zero]

theorem empty_value {V : Type} [DecidableEq V] (G : SimpleGraph V) : value G ∅ = 0 := by
  rw [recurrence]
  apply Lax366914Proofs.SG.mex_eq
  · simp [moves]
  · simp

/-- Additivity for a finite indexed family. A single part may itself
have many components. -/
theorem family_value {V : Type} [DecidableEq V] (G : SimpleGraph V) (p : I → Finset V)
    (sep : ∀ i j, i ≠ j → ∀ x ∈ p i, ∀ y ∈ p j, x ≠ y ∧ ¬ G.Adj x y) :
    value G (Finset.univ.biUnion p) = total fun i => value G (p i) := by
  have aux (s : Finset I) :
      value G (s.biUnion p) = s.fold Nat.xor 0 fun i => value G (p i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.biUnion_empty, empty_value, Finset.fold_empty]
    | insert i s hi ih =>
      have cross (x) (hx : x ∈ p i) (y) (hy : y ∈ s.biUnion p) : x ≠ y ∧ ¬ G.Adj x y := by
        obtain ⟨j,hj,hy⟩ := Finset.mem_biUnion.mp hy
        exact sep i j (fun e => hi (e.symm ▸ hj)) x hx y hy
      rw [Finset.biUnion_insert, independent G (p i) (s.biUnion p)
        (Finset.disjoint_left.mpr fun {_} hx hy => (cross _ hx _ hy).1 rfl)
        (fun x hx y hy => (cross x hx y hy).2), ih, Finset.fold_insert hi]
      rfl
  exact aux _

variable {n : ℕ}

def grove (S : Finset (Vertex n)) (i : Fin n) := Finset.univ.biUnion (piece S i)

theorem mem_grove {S : Finset (Vertex n)} {i : Fin n} {x : Vertex n} :
    x ∈ grove S i ↔ ∃ k, x ∈ piece S i k := by
  simp [grove]

variable (D : Geography.Input) (c : Fin D.n → Bool) (hc : Geography.Bipartition D c)

theorem grove_value (S : Finset (Vertex D.n)) (i : Fin D.n) :
    value (graph D c) (grove S i) =
      total fun k => Tree.sg (copy (lab c i) k) (slice S i k) := by
  unfold grove
  rw [family_value]
  · simp only [piece_value]
  intro k l ne x hx y hy
  obtain ⟨_,u,rfl⟩ := mem_piece.mp hx
  obtain ⟨_,v,rfl⟩ := mem_piece.mp hy
  exact ⟨by simp [limb, ne], fun a => ne (adj_index a).2⟩

theorem forest_partition (S : Finset (Vertex D.n)) :
    (layout D c hc).P S = Finset.univ.biUnion (grove S) := by
  ext x
  rw [Board.mem_P, Finset.mem_biUnion]
  constructor
  · rintro ⟨hx,ho⟩
    rcases x with i | i | ⟨i,k,v⟩
    · exact False.elim ((ho i).1 rfl)
    · exact False.elim ((ho i).2 rfl)
    · exact ⟨i, Finset.mem_univ i, mem_grove.mpr ⟨k, mem_piece.mpr ⟨hx,v,rfl⟩⟩⟩
  · rintro ⟨i,_,hi⟩
    obtain ⟨k,hk⟩ := mem_grove.mp hi
    obtain ⟨hx,v,rfl⟩ := mem_piece.mp hk
    exact ⟨hx, no_post D c hc i k v⟩

/-- XOR over every site and every physical copy. No regularity
assumption, condition on the source degrees, or reachability premise. -/
theorem forest_value (S : Finset (Vertex D.n)) :
    (layout D c hc).forest S =
      total fun i => total fun k => Tree.sg (copy (lab c i) k) (slice S i k) := by
  rw [Board.forest, forest_partition]
  change value (graph D c) _ = _
  rw [family_value]
  · simp only [grove_value]
  intro i j ne x hx y hy
  obtain ⟨k,hk⟩ := mem_grove.mp hx
  obtain ⟨l,hl⟩ := mem_grove.mp hy
  obtain ⟨_,u,rfl⟩ := mem_piece.mp hk
  obtain ⟨_,v,rfl⟩ := mem_piece.mp hl
  exact ⟨by simp [limb, ne], fun a => ne (adj_index a).1⟩

end PAK.Core
