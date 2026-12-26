import PAK.Balance

/-! Locate an arbitrary forest move and compute its effect using the tree lemma. -/
namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

variable {D : Geography.Input} {c : Fin D.n → Bool} {hc : Geography.Bipartition D c}
  {S : Finset (Vertex D.n)} {i : Fin D.n} {k : Fin 38} {u v : Fin 43}

local notation "L" => layout D c hc

theorem locate {e : Vertex D.n × Vertex D.n} (he : e ∈ moves (L).graph ((L).P S)) :
    ∃ i k u v, e = (limb i k u, limb i k v) := by
  rcases e with ⟨x,y⟩
  obtain ⟨hx,hy,a⟩ := (mem_moves _).mp he
  have loc (z : Vertex D.n) (h : z ∈ (L).P S) : ∃ j l w, z = limb j l w := by
    have f := ((L).mem_P.mp h).2
    rcases z with j | j | ⟨j,l,w⟩
    · exact ((f j).1 rfl).elim
    · exact ((f j).2 rfl).elim
    · exact ⟨j,l,w,rfl⟩
  obtain ⟨i,k,u,rfl⟩ := loc x hx
  obtain ⟨j,l,v,rfl⟩ := loc y hy
  obtain ⟨rfl,rfl⟩ := adj_index (D := D) (c := c) a
  exact ⟨_,_,_,_,rfl⟩

def Hit {n : ℕ} (c : Fin n → Bool) (S : Finset (Vertex n)) (i : Fin n) (k : Fin 38)
    (u v : Fin 43) : Prop :=
  (u.val,v.val) ∈ moves (Tree.graph (copy (lab c i) k)) (slice S i k)

theorem hit (he : (limb i k u, limb i k v) ∈ moves (L).graph ((L).P S)) :
    Hit c S i k u v := by
  obtain ⟨hu,hv,h⟩ := (mem_moves _).mp he
  exact (mem_moves _).mpr ⟨slice_at.mpr ((L).sub hu), slice_at.mpr ((L).sub hv),
    (adj_limb (D := D) (c := c)).mp h⟩

theorem slice_remove {n : ℕ} (S : Finset (Vertex n)) (i : Fin n) (k : Fin 38) (u v : Fin 43) :
    slice (remove S (limb i k u) (limb i k v)) i k = remove (slice S i k) u.val v.val := by
  simp only [remove, slice_erase]

theorem slice_remove_other {n : ℕ} {S : Finset (Vertex n)} {i j : Fin n}
    {k l : Fin 38} {u v : Fin 43} (h : j ≠ i ∨ l ≠ k) :
    slice (remove S (limb i k u) (limb i k v)) j l = slice S j l := by
  simp only [remove, slice_erase_other _ h]

section
variable {n : ℕ} {c : Fin n → Bool} {S : Finset (Vertex n)} {i : Fin n}
  {k : Fin 38} {u v : Fin 43}
local notation "rowAt" => copy (lab c i) k

theorem hit_high (h : Hit c S i k u v) (ok : intact c S i k) :
    Exits.U (lab c i) (Tree.sg rowAt (slice S i k) ^^^
      Tree.sg rowAt (remove (slice S i k) u.val v.val)) := by
  have hh := label_cases c i
  have hi := valid_index hh k
  unfold intact at ok
  unfold Hit at h
  rw [ok] at h ⊢
  rw [show Tree.sg rowAt (Tree.full rowAt) = 12 ^^^ lab c i from (Tree.intact hh hi).1]
  exact Tree.internal hh hi h

theorem hit_exception (r : site c S i) (h : Hit c S i k u v)
    (damaged : ¬ intact c S i k) :
    A i ∈ S ∧ B i ∉ S ∧ k.val < 32 ∧
    Tree.Remnant (lab c i) (index (lab c i) k) (slice S i k) := by
  have non : slice S i k ≠ ∅ := Finset.ne_empty_of_mem ((mem_moves _).mp h).1
  unfold site at r
  split at r
  next a =>
    split at r
    · exact (damaged (r k)).elim
    next b =>
      have lt : k.val < 32 := lt_of_not_ge fun le => non (r.1 _ le)
      exact ⟨a,b,lt,(r.2.1 k ⟨lt,damaged⟩).resolve_left non⟩
  next =>
    split at r
    · specialize r k
      split at r
      · exact (damaged r).elim
      · exact (non r).elim
    · exact (non (r k)).elim

theorem hit_bound (r : site c S i) (h : Hit c S i k u v) :
    Tree.sg rowAt (slice S i k) ^^^ Tree.sg rowAt (remove (slice S i k) u.val v.val) < 16 := by
  by_cases ok : intact c S i k
  · exact (hit_high h ok).2.1
  have hh := label_cases c i
  have rem := (hit_exception r h ok).2.2.2
  exact (Tree.remnant hh (valid_index hh k) rem).2.2 _ _ h

end
end PAK.Core
