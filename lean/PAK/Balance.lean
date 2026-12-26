import PAK.Change
import PAK.CoreBasics

/-!
# The forest bound, cancellation and entrance supply

For both labels, intact copies at a given site have one common value.
A site with both posts has 38 such copies. An exit-only site has 14.
Both totals vanish. Only entrance-only sites can contribute to the XOR.
-/
namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

variable {n : ℕ} {c : Fin n → Bool} {S : Finset (Vertex n)} {i : Fin n} {k : Fin 38}

theorem intact_value (a : intact c S i k) :
    Tree.sg (copy (lab c i) k) (slice S i k) = 12 ^^^ lab c i := by
  have hh := label_cases c i
  unfold intact at a
  rw [a]
  exact (Tree.intact hh (valid_index hh k)).1

theorem slice_cases (r : site c S i) (k : Fin 38) :
    slice S i k = ∅ ∨ intact c S i k ∨
      Tree.Remnant (lab c i) (index (lab c i) k) (slice S i k) := by
  unfold site at r
  split at r <;> split at r
  · exact .inr (.inl (r k))
  · by_cases hk : 32 ≤ k.val
    · exact .inl (r.1 k hk)
    by_cases h : intact c S i k
    · exact .inr (.inl h)
    exact (r.2.1 k ⟨by omega,h⟩).imp_right Or.inr
  · specialize r k
    split at r
    · exact .inr (.inl r)
    · exact .inl r
  · exact .inl (r k)

theorem slice_small (r : site c S i) (k : Fin 38) :
    Tree.sg (copy (lab c i) k) (slice S i k) < 16 := by
  have hh := label_cases c i
  rcases slice_cases r k with e | full | damaged
  · rw [e, Tree.sg, empty_value]
    decide
  · rw [intact_value full]
    exact Nat.xor_lt_two_pow (n := 4) (by decide) (by omega)
  · exact (Tree.remnant hh (valid_index hh k) damaged).1

private theorem even_copies {h : ℕ} (hh : h = 4 ∨ h = 8) :
    (total fun _ : Fin 38 => 12 ^^^ h) = 0 ∧
    (total fun k : Fin 38 => if 24 ≤ k.val then 12 ^^^ h else 0) = 0 := by
  rcases hh with rfl | rfl <;> decide +kernel

theorem site_zero (r : site c S i) (p : A i ∈ S → B i ∈ S) :
    (total fun k => Tree.sg (copy (lab c i) k) (slice S i k)) = 0 := by
  have pair := even_copies (label_cases c i)
  unfold site at r
  split at r
  next a =>
    rw [if_pos (p a)] at r
    refine Eq.trans (congrArg total (funext fun k => intact_value (r k))) pair.1
  next =>
    split at r
    · refine Eq.trans (congrArg total ?_) pair.2
      funext k
      specialize r k
      split at r
      next hk => rw [if_pos hk]; exact intact_value r
      next hk => rw [if_neg hk, r, Tree.sg, empty_value]
    · apply total_zero
      intro k
      rw [r k, Tree.sg, empty_value]

variable (D : Geography.Input) (b : Fin D.n → Bool) (hc : Geography.Bipartition D b)
local notation "L" => layout D b hc

theorem small : Goal.small D b hc := by
  intro S r
  rw [forest_value]
  exact total_small _ fun i => total_small _ (slice_small (r.2.2 i))

theorem balanced : Goal.balanced D b hc := by
  intro S r sub
  rw [forest_value]
  exact total_zero _ fun i => site_zero (r.2.2 i) fun a =>
    (L).mem_B.mp (sub ((L).mem_A.mpr a))

theorem start_forest : (L).forest (live D b) = 0 := by
  apply balanced D b hc (initial D b hc)
  rw [exits]
  exact Finset.subset_univ _

/-- At a lone entrance any permitted offset can still be chosen physically. -/
theorem supply : Goal.supply D b hc := by
  intro S i r a nb q hq hblock
  obtain ⟨k, hk, eq, full⟩ := intact_supply r ((L).mem_A.mp a)
    (fun h => nb ((L).mem_B.mpr h)) hq hblock
  have hh := label_cases b i
  have hi := valid_index hh k
  let t := copy (lab b i) k
  have hx : t.x ∈ slice S i k := by
    rw [show slice S i k = Tree.full t from full]
    exact Finset.mem_range.mpr (mark_spec hh hi (.inl rfl)).1
  obtain ⟨v,hv,ex⟩ := Finset.mem_image.mp hx
  refine ⟨limb i k v, (L).mem_P.mpr ⟨(Finset.mem_filter.mp hv).2, no_post D b hc i k v⟩,
    ⟨by simp [layout, A, limb], .inl (.entrance i k v hk ex)⟩, ?_⟩
  refine (forest_erase D b hc S i k v).trans ?_
  rw [intact_value full, show slice S i k = Tree.full t from full, ex]
  exact (Tree.intact hh hi).2.1.trans eq

end PAK.Core
