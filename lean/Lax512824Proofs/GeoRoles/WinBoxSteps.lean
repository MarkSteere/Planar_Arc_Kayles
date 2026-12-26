import Lax512824Proofs.GeoRoles.WinTools
import Lax512824Proofs.GeoRoles.GapEndsUnique
import Lax512824Proofs.GeoRoles.GapCounts
import Lax512824Proofs.GeoRoles.BoxCounts

/-! A gap identifies the two possible forced steps at its ends.
For a known source there is only one outgoing gap. -/
namespace Lax512824Proofs.GeoRoles.WinnerReview
open Lax512824Proofs.GeoRoles.DrawingReview

private theorem same_target {u v w : Site} {gs : List (Site × Site)}
    (hn : (gs.map Prod.fst).Nodup) (hv : (u,v) ∈ gs) (hw : (u,w) ∈ gs) : v = w := by
  induction gs with
  | nil => cases hv
  | cons g gs ih =>
    obtain ⟨h, hn⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hv with rfl | hv' <;> rcases List.mem_cons.mp hw with he | hw
    · exact (Prod.mk.inj he).2.symm
    · exact (h (List.mem_map.mpr ⟨_,hw,rfl⟩)).elim
    · subst g
      exact (h (List.mem_map.mpr ⟨_,hv',rfl⟩)).elim
    · exact ih hn hv' hw

theorem source_arc (f : Matrix) {u v : Site} (hg : (u,v) ∈ f.diagram.links) (y : Role) :
    (.site u, y) ∈ f.diagram.links.flatMap gapEdges ↔ y = .mid u v := by
  rw [site_gap_out]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [same_target (gap_sources_unique f) ht hg]
  · exact fun h => ⟨v,hg,h⟩

theorem only_step (f : Matrix) {x y : Role}
    (h : ∀ z, (x,z) ∈ f.diagram.arcs ↔ z = y) (s : List Role) :
    wins f.diagram x s ↔ y ∉ s ∧ ¬ wins f.diagram y (y :: s) := by
  rw [wins_iff]
  simp [legal, h, and_assoc]

theorem mid_step (f : Matrix) {u v : Site} (hg : (u,v) ∈ f.diagram.links) (s : List Role) :
    wins f.diagram (.mid u v) s ↔ .site v ∉ s ∧ ¬ wins f.diagram (.site v) (.site v :: s) := by
  apply only_step
  intro y
  rw [Diagram.arcs, List.mem_append, mid_gap_out]
  simp [hg, List.mem_flatMap, boxEdges]

theorem bend_step (f : Matrix) {o : Occ} {v : Site}
    (hg : (.bend o,v) ∈ f.diagram.links) (s : List Role) :
    wins f.diagram (.site (.bend o)) s ↔
      .mid (.bend o) v ∉ s ∧ ¬ wins f.diagram (.mid (.bend o) v) (.mid (.bend o) v :: s) := by
  apply only_step
  intro y
  rw [Diagram.arcs, List.mem_append, source_arc f hg]
  simp [List.mem_flatMap, boxEdges]

end Lax512824Proofs.GeoRoles.WinnerReview
