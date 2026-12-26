import PAK.AssembleMaps
import PAK.Insert

/-!
# Inserting all sites

An intermediate drawing with the base of every site suffices. At each
step the free triangle is chosen in the drawing produced by the previous
step, so earlier sites are protected along with the post graph.
-/

namespace PAK.Geometry
open Lax366914 PAK.Construction Lax68.Planar Lax68.StraightLineDrawings
open scoped Classical
open Assembly

variable {D : Geography.Input} (c : Fin D.n → Bool)

/-- Insert the ordinary sites indexed by s, leaving every post fixed. -/
theorem draw_sites (sites : ∀ h, h = 4 ∨ h = 8 → SiteDrawn h)
    (p : StraightLineDrawing (postGraph D)) (s : Finset (Fin D.n)) :
    ∃ q : StraightLineDrawing (frame D c s),
      ∀ j, q.point (fa c s j) = p.point (.inl j) ∧ q.point (fb c s j) = p.point (.inr j) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨start_drawing p c, fun _ => ⟨rfl,rfl⟩⟩
  | @insert i s hi ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨d,ha,hb,bd⟩ := sites _ (label_cases c i)
    obtain ⟨r,keep⟩ := insert_drawing (H := frame D c (insert i s)) q d (base_edge i) ha hb
      (fun v a b => let t := bd v a b; ⟨t.1,t.2.1.le,t.2.2.le⟩)
      (oldPart c s i) (newPart c s i) (old_inj c s i) (new_inj c s i)
      rfl rfl (overlap c s i hi) (cover c s i) (edges D c s i)
    exact ⟨r, fun j => ⟨(keep (fa c s j)).trans (hq j).1, (keep (fb c s j)).trans (hq j).2⟩⟩

/-- Planarity of the actual unpadded graph follows from the drawing of its
post graph and the two ordinary site templates. -/
theorem board_of_posts (sites : ∀ h, h = 4 ∨ h = 8 → SiteDrawn h)
    (h : IsPlanar (postGraph D)) : IsPlanar (Core.boardGraph D c) := by
  obtain ⟨p⟩ := h
  obtain ⟨q,_⟩ := draw_sites c sites p Finset.univ
  exact finish_frame ⟨q⟩

end PAK.Geometry
