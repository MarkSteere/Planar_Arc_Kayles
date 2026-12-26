import PAK.Spare
import PAK.Repair

/-! Every high forest attack has a reply. -/
namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

variable (D : Geography.Input) (c : Fin D.n → Bool) (hc : Geography.Bipartition D c)
local notation "L" => layout D c hc

theorem internalHigh (hd : Goal.degree D) : Goal.internalHigh D c hc := by
  intro S e rs he hi
  obtain ⟨i,k,u,v,rfl⟩ := locate he
  have m := hit he
  have s := rs.2.2 i
  by_cases b : B i ∈ S
  · have full : intact c S i k := by
      by_contra h
      exact (hit_exception s m h).2.1 b
    apply Board.internal_exit_reply (bad := blocked k) hd rs.2.1 ((L).mem_B.mpr b) he
    · change Exits.U (lab c i) ((L).forest S ^^^ value (graph D c)
        (remove ((L).P S) (limb i k u) (limb i k v)))
      rw [forest_remove]
      exact hit_high m full
    · apply safeExits
      · intro l hl ne
        exact (slice_remove_other (.inr ne)).trans (exit_intact rs b hl)
      · intro l w ne diff mark
        exact repair rs b m ne diff mark
  · have ha : A i ∈ S := by
      by_contra no
      rw [site,if_neg no,if_neg b] at s
      exact Finset.ne_empty_of_mem ((mem_moves _).mp m).1 (s k)
    exact high_at_entrance rs ha b he hi

end PAK.Core
