import Lax366914Proofs.OneExitDegree
import Lax366914Proofs.OneExitPlane
import Lax366914Proofs.OneExitWinner

namespace Lax366914Proofs.OneExit
open Lax366914.Geography
open scoped Classical

variable {G H : Input}

/-- The intermediate vertex x and the new start both have the color opposite
to that of the old start. The vertex y keeps the color of the old start. -/
private def tint (c : Fin G.n → Bool) : Label G → Bool
  | .start | .x => !(c G.start)
  | .y => c G.start
  | .old v | .leaf _ v => c v

private theorem colors (hG : OriginalClass G) (C : Coding G H) : ∃ c, Bipartition H c := by
  obtain ⟨c,hc⟩ := hG.2.1
  refine ⟨fun i => tint (G := G) c (C.name i),?_⟩
  intro i j h
  change tint (G := G) c (C.name i) ≠ tint (G := G) c (C.name j)
  rcases (C.arc i j).mp h with
      ⟨hi,hj⟩ | ⟨_,⟨hi,hj⟩ | ⟨hi,hj⟩⟩ | ⟨u,v,he,hi,hj⟩
  · rw [hi,hj]; simp [tint]
  · rw [hi,hj]; simp [tint]
  · rw [hi,hj]; simp [tint]
  · have hs : tint (G := G) c (src G u v) = c u := by
      unfold src
      split
      · next h => rw [h.1]; rfl
      · rfl
    have hd : tint (G := G) c (dest G u v) = c v := by
      unfold dest; split <;> rfl
    rw [hi,hj,hs,hd]
    exact hc u v he.2.1

private def reached (C : Coding G H) (a : Label G) : Prop :=
  (underlying H).Reachable H.start (C.idOf a)

private theorem root_reached (hG : OriginalClass G) (C : Coding G H) :
    reached C (.old G.start) := by
  have h := C.lift_path hG (edge_s G)
  rw [C.index C.start] at h
  exact h

private theorem y_reached (hG : OriginalClass G) (C : Coding G H) (hf : fork G) :
    reached C .y :=
  SimpleGraph.Reachable.trans (root_reached hG C)
    ((C.lift_path hG (edge_x hf)).trans (C.lift_path hG (edge_y hf)))

private theorem next_reached (hG : OriginalClass G) (C : Coding G H)
    {u v : Fin G.n} (h : retained G u v) (hu : reached C (.old u)) :
    reached C (dest G u v) := by
  have hs : reached C (src G u v) := by
    unfold src
    split
    · next hd => exact y_reached hG C hd.2.1
    · exact hu
  exact SimpleGraph.Reachable.trans hs (C.lift_path hG (direct h))

private theorem old_reached (hG : OriginalClass G) (C : Coding G H)
    {v : Fin G.n} (hr : reach G v) (hn : ¬ splitSink G v) :
    reached C (.old v) := by
  unfold reach at hr
  induction hr with
  | refl => exact root_reached hG C
  | @tail u v hr he ih =>
    have h : retained G u v := ⟨hr,he⟩
    have hp := next_reached hG C h (ih (fun hs => sink hG hs v he.1))
    rwa [dest,if_neg hn] at hp

private theorem connected (hG : OriginalClass G) (C : Coding G H) :
    (underlying H).Connected := by
  have all : ∀ a, live G a → reached C a := by
    rintro (_|_|_|v|⟨u,v⟩) ha
    · unfold reached
      rw [C.index C.start]
    · exact SimpleGraph.Reachable.trans (root_reached hG C) (C.lift_path hG (edge_x ha))
    · exact y_reached hG C ha
    · exact old_reached hG C ha.1 ha.2
    · obtain ⟨he,hs⟩ := show retained G u v ∧ splitSink G v from ha
      have hp := next_reached hG C he
        (old_reached hG C he.1 (fun hu => sink hG hu v he.2.1))
      rwa [dest,if_pos hs] at hp
  refine ((underlying H).connected_iff_exists_forall_reachable).mpr ⟨H.start,?_⟩
  intro i
  have h := all _ (C.used i)
  unfold reached at h
  rwa [C.lookup] at h

/-- Reindexing the live labels in any order gives the required
one-exit instance. The first move from its new start stands for the
first marking in the original convention. -/
theorem transform (G : Input) (hG : OriginalClass G) (L : List (Label G))
    (hL : L.Nodup) (cov : ∀ a, a ∈ L ↔ live G a) :
    ∃ H : Input, word H =
      List.replicate L.length true ++ [false] ++ L.map (fun a => decide (a = .start)) ++
        L.flatMap (fun a => L.map fun b => decide (edge G a b)) ∧
      Valid H ∧ outdegree H H.start = 1 ∧ (Winning H ↔ ¬ Winning G) := by
  obtain ⟨H,hw,⟨C⟩⟩ := name_output G L hL cov
  obtain ⟨hi,ho⟩ := degrees_start C
  have hdeg := degrees hG C
  refine ⟨H,hw,?_,ho,winner hG C⟩
  exact ⟨⟨Plane.planar hG C,colors hG C,fun i => (hdeg i).2.2⟩,
    connected hG C,fun i => ⟨(hdeg i).1,(hdeg i).2.1⟩,hi,ho.ge⟩

end Lax366914Proofs.OneExit
