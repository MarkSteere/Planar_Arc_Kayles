import PAK.Damage
import PAK.Attack

/-! Low moves can hit only a remnant in an entrance-only site.
The resulting component is admitted by the recursive closure rule. -/
namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical
variable (D : Geography.Input) (c : Fin D.n → Bool) (hc : Geography.Bipartition D c)
local notation "L" => layout D c hc

theorem low : Goal.low D c hc := by
  intro S e rs h d
  obtain ⟨i,k,u,v,rfl⟩ := locate h
  have m := hit h
  change (L).forest S ^^^ value (graph D c) (remove ((L).P S) (limb i k u) (limb i k v)) < 4 at d
  rw [forest_remove] at d
  have no : ¬ intact c S i k := fun t => Nat.not_le.mpr d (hit_high m t).1
  obtain ⟨a,b,hk,rem⟩ := hit_exception (rs.2.2 i) m no
  let T := remove S (limb i k u) (limb i k v)
  have sub : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have uniq : Posts.Unique ((L).A T) ((L).B T) := by
    obtain ⟨ae,be,_⟩ := (L).internal S (no_post D c hc i k u) (no_post D c hc i k v)
    unfold T
    rw [ae,be]
    exact rs.2.1
  have at' : A i ∈ T := by
    have ha : A i ≠ limb i k u := by simp [A,limb]
    have hv : A i ≠ limb i k v := by simp [A,limb]
    simp [T,remove,ha,hv,a]
  apply after_damage rs sub uniq at' (fun t => b (sub t)) hk (fun _ _ _ ne => slice_remove_other ne)
  · intro l n h' same
    have good := rs.2.2 i
    rw [site,if_pos a,if_neg b] at good
    by_contra bad
    exact n (good.2.2 l k ⟨h',bad⟩ ⟨hk,no⟩ same)
  · intro t comp
    unfold T at comp
    rw [slice_remove] at comp
    exact .next rem m d comp

end PAK.Core
