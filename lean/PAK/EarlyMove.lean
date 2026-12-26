import PAK.Available
import PAK.Routes

/-!
# Early route moves

If both endpoints initially have both posts, the reply consumes the exit
of the head site. Its remaining copies now detach. No other site loses a
tree vertex and the exit-only sites are a subset of the original ones.
-/
namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open Lax783278.ArcKayles
open scoped Classical
variable {D : Geography.Input} {c : Fin D.n → Bool} {hc : Geography.Bipartition D c}
  {S : Finset (Vertex D.n)} {i j : Fin D.n}
local notation "L" => layout D c hc

private theorem after_early (rs : regular D c hc S)
    (k : Fin 38) (v : Fin 43) :
    (L).After (regular D c hc)
      (remove (remove S (B i) (A j)) (B j) (limb j k v)) := by
  apply after_posts rs
  · apply Finset.Subset.trans (Finset.erase_subset _ _)
    apply Finset.Subset.trans (Finset.erase_subset _ _)
    exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  · obtain ⟨ta,tb,_⟩ := (L).external S i j
    obtain ⟨ua,ub,_⟩ := (L).exit_spoke (remove S ((L).b i) ((L).a j)) j
      (no_post D c hc j k v)
    change Posts.Unique
      ((L).A (remove (remove S ((L).b i) ((L).a j)) ((L).b j) (limb j k v)))
      ((L).B (remove (remove S ((L).b i) ((L).a j)) ((L).b j) (limb j k v)))
    rw [ua,ub,ta,tb]
    have old {u : Fin D.n} (h : u ∈ (((L).B S).erase i).erase j)
        (a : u ∉ ((L).A S).erase j) : u ∈ (L).B S ∧ u ∉ (L).A S := by
      obtain ⟨ne,h⟩ := Finset.mem_erase.mp h
      exact ⟨(Finset.mem_erase.mp h).2, fun e => a (Finset.mem_erase.mpr ⟨ne,e⟩)⟩
    intro x hx ax y hy ay
    exact rs.2.1 _ (old hx ax).1 (old hx ax).2 _ (old hy ay).1 (old hy ay).2
  · intro u l h
    have ne : u ≠ j := by
      rintro rfl
      simp [active,remove] at h
    have mem (w : Fin 43) :
        limb u l w ∈ remove (remove S (B i) (A j)) (B j) (limb j k v) ↔ limb u l w ∈ S := by
      simp [remove,limb,A,B,ne]
    simp only [slice,mem]

variable (D c hc)

/-- The exact exit table of the head site supplies the required reply. -/
theorem early (hd : Goal.degree D) : Goal.early D c hc := by
  intro S i j rs ib ia ja jb arc
  apply Board.early_reply hd rs.2.1 ib ia ja jb arc
  · rw [((L).external S i j).2.2]
    exact realizes (hc := hc) (fun _ h => exit_intact rs ((L).mem_B.mp jb) h)
  · intro y hy a
    obtain ⟨k,v,rfl,_⟩ := exit_limb hy a
    exact after_early rs k v

end PAK.Core
