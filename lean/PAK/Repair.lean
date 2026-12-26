import PAK.Attack
import PAK.Safe
import PAK.Damage

/-!
# Damage from a forest attack followed by an exit spoke

At an exit-only site every surviving copy detaches. If the entrance
survives, two different indices can each have a new remnant. In either
case the second move restores a regular position with detached pieces.
-/
namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

variable {D : Geography.Input} {c : Fin D.n → Bool} {hc : Geography.Bipartition D c}
  {S : Finset (Vertex D.n)} {i : Fin D.n} {k l : Fin 38} {u v w : Fin 43}
local notation "L" => layout D c hc
local notation "T" => remove S (limb i k u) (limb i k v)
local notation "Z" => remove T (B i) (limb i l w)

theorem repair (rs : regular D c hc S) (b : B i ∈ S) (m : Hit c S i k u v)
    (ne : l ≠ k) (diff : l.val < 32 → k.val < 32 → index (lab c i) l ≠ index (lab c i) k)
    (mark : ExitMark (lab c i) l w) : (L).After (regular D c hc) Z := by
  have sub : Z ⊆ S := by
    intro z hz
    simp only [remove, Finset.mem_erase] at hz
    exact hz.2.2.2.2
  have uniq : Posts.Unique ((L).A Z) ((L).B Z) := by
    obtain ⟨pa,pb,_⟩ := (L).internal S (no_post D c hc i k u) (no_post D c hc i k v)
    obtain ⟨qa,qb,_⟩ := (L).exit_spoke T i (no_post D c hc i l w)
    change Posts.Unique ((L).A (remove T ((L).b i) (limb i l w)))
      ((L).B (remove T ((L).b i) (limb i l w)))
    rw [qa,qb,pa,pb]
    exact fun j bj aj p bp ap =>
      rs.2.1 j (Finset.mem_erase.mp bj).2 aj p (Finset.mem_erase.mp bp).2 ap
  have nb : B i ∉ Z := by simp [remove]
  have post (j : Fin D.n) (a : Fin 38) : slice ((T).erase (B i)) j a = slice T j a := by
    have eq (z : Fin 43) : limb j a z ∈ (T).erase (B i) ↔ limb j a z ∈ T := by
      simp [limb,B]
    simp only [slice,eq]
  have same (j : Fin D.n) (a : Fin 38) (p : j ≠ i ∨ (a ≠ k ∧ a ≠ l)) :
      slice Z j a = slice S j a := by
    have e : slice Z j a = slice ((T).erase (B i)) j a :=
      slice_erase_other w (p.imp_right And.right)
    rw [e,post]
    exact slice_remove_other (p.imp_right And.left)
  by_cases ha : A i ∈ Z
  · have all := rs.2.2 i
    rw [site, if_pos (sub ha), if_pos b] at all
    let K := fun a : Fin 38 => a.val < 32 ∧ (a = k ∨ a = l)
    apply after_damages (K := K) rs sub uniq ha nb (fun _ f => f.1)
    · intro j a act e
      apply same
      by_cases ji : j = i
      · subst j
        have lt := (act.resolve_right (fun h => nb h.1)).2
        exact .inr ⟨fun h => e.resolve_left (not_not.mpr rfl) ⟨lt,.inl h⟩,
          fun h => e.resolve_left (not_not.mpr rfl) ⟨lt,.inr h⟩⟩
      · exact .inl ji
    · intro a h d da _ ed
      refine ⟨?_,all d⟩
      intro f
      rcases h with ⟨ak,h|h⟩ <;> subst a
      all_goals rcases f with ⟨dl,f|f⟩ <;> subst d
      all_goals first | exact da rfl | exact diff dl ak ed | exact diff ak dl ed.symm
    · intro a h d comp
      rcases h with ⟨lt,h|h⟩ <;> subst a
      · have e : slice Z i k = slice ((T).erase (B i)) i k := slice_erase_other w (.inr ne.symm)
        rw [e,post,slice_remove,show slice S i k = _ from all k] at comp
        unfold Hit at m
        rw [show slice S i k = _ from all k] at m
        exact Tree.Family.firstEdge m comp
      · have y := (mark.resolve_right (fun h => Nat.not_le.mpr lt h.1)).2.2
        have e : slice Z i l = (slice ((T).erase (B i)) i l).erase w.val := slice_erase _ _ _ _
        rw [e,post,slice_remove_other (.inr ne),show slice S i l = _ from all l] at comp
        exact Tree.Family.firstMark y comp
  · apply after_posts rs sub uniq
    intro j a act
    apply same
    exact .inl (by rintro rfl; exact act.elim (fun h => ha h.1) (fun h => nb h.1))

end PAK.Core
