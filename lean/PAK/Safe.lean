import PAK.Available

/-!
# The exit table after an attack on a copy

A private exit attack disables its occurrence. For a shared copy we
exclude the whole index, including its undamaged twin. An attack on
a private entrance disables no exit.
-/
namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open Lax783278.ArcKayles
open scoped Classical

def blocked (k : Fin 38) : Option Exits.Source :=
  if h : 32 ≤ k.val then some (.inl ⟨k.val - 32, by omega⟩)
  else if 24 ≤ k.val then some (.inr ⟨(k.val - 24) / 2, by omega⟩)
  else none

private theorem private_ok {m : Fin 6} {k : Fin 38}
    (open' : some (.inl m) ≠ blocked k) : privateSlot m ≠ k := by
  rintro rfl
  have lo : 32 ≤ (privateSlot m).val := by simp [privateSlot]
  apply open'
  rw [blocked, dif_pos lo]
  congr 2
  exact Fin.ext (by simp [privateSlot])

private theorem shared_ok {h : ℕ} {q : Fin 4} {k : Fin 38}
    (open' : some (.inr q) ≠ blocked k) (lt : k.val < 32) :
    index h (sharedSlot q) ≠ index h k := by
  rw [shared_index]
  by_cases lo : k.val < 24
  · rw [index, if_pos lo]
    split <;> omega
  · rw [index, if_neg lo, if_pos lt]
    intro eq
    apply open'
    rw [blocked, dif_neg (by omega), if_pos (by omega)]
    exact congrArg (fun z : Fin 4 => some (Sum.inr z)) (Fin.ext eq)

variable {D : Geography.Input} {c : Fin D.n → Bool} {hc : Geography.Bipartition D c}
  {T : Finset (Vertex D.n)} {i : Fin D.n} {k : Fin 38}
local notation "L" => layout D c hc

private theorem is_exit {l : Fin 38} {v : Fin 43}
    (adj : (L).graph.Adj ((L).b i) (limb i l v)) :
    ExitMark (lab c i) l v := by
  change (graph D c).Adj (B i) (limb i l v) at adj
  rcases adj.2 with h | h
  · cases h with
    | exit _ _ _ mark => exact mark
  · cases h

/-- The premise on replies concerns only exit moves away from the attacked
copy and, for two shared copies, at different indices. -/
theorem safeExits
    (full : ∀ l : Fin 38, 24 ≤ l.val → l ≠ k → intact c T i l)
    (restore : ∀ (l : Fin 38) (v : Fin 43), l ≠ k →
      (l.val < 32 → k.val < 32 → index (lab c i) l ≠ index (lab c i) k) →
      ExitMark (lab c i) l v → (L).After (regular D c hc) (remove T (B i) (limb i l v))) :
    (L).SafeExits (regular D c hc) T i (blocked k) := by
  constructor
  · intro m ok
    have ne := private_ok ok
    have le : 32 ≤ (privateSlot m).val := by simp [privateSlot]
    obtain ⟨v,hv,adj,delta⟩ := private_mark (hc := hc) m (full _ (by omega) ne)
    exact ⟨_,hv,adj,restore _ _ ne (by omega) (is_exit adj),delta⟩
  · intro q j d ok tab
    have low : 24 ≤ (sharedSlot q).val := by simp [sharedSlot]
    have high : (sharedSlot q).val < 32 := by simp only [sharedSlot]; omega
    have diff := shared_ok (h := lab c i) ok
    have ne : sharedSlot q ≠ k := by
      intro e
      exact diff (e ▸ high) (congrArg (index (lab c i)) e)
    obtain ⟨v,hv,adj,delta,_⟩ :=
      shared_mark (hc := hc) low high (shared_index _ q) (full _ low ne) tab
    exact ⟨_,hv,adj,restore _ _ ne (fun _ => diff) (is_exit adj),delta⟩

end PAK.Core
