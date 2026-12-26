import Lax512824Proofs.GeoRoles.BaseUnique
import Lax512824Proofs.GeoRoles.GapUnique

/-!
The four blocks of roles have different constructors. Within a box the
part identifies the vertex. Across boxes the ordered pair of occurrences
identifies the box, even if the formula has repeated clauses.
-/
namespace Lax512824Proofs.GeoRoles

theorem crossings_nodup (r : Order) {os : List Occ} (ho : os.Nodup) :
    (crossings r os).Nodup := by
  refine nd_flat ho (fun _ _ => nd_map (nd_filter ho) (fun _ _ e => congrArg Box.horiz e)) ?_
  intro _ _ _ _ c h₁ h₂
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁
  obtain ⟨_, _, e⟩ := List.mem_map.mp h₂
  exact congrArg Box.vert e.symm

private theorem boxes_unique {cs : List Box} (hc : cs.Nodup) :
    (cs.flatMap boxRoles).Nodup := by
  have hp : Part.all.Nodup := by decide
  refine nd_flat hc (fun _ _ => nd_map hp (by simp)) ?_
  intro c _ c' _ x hx hy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨_, _, e⟩ := List.mem_map.mp hy
  cases e
  rfl

theorem Matrix.roles_nodup (f : Matrix) : f.diagram.roles.Nodup := by
  have hb : f.diagram.boxes.Nodup := crossings_nodup f.order f.occurrences_nodup
  have hg : f.diagram.links.Nodup :=
    gaps_flat_nodup f.order f.occurrences f.diagram.boxes f.occurrences_nodup hb
  refine nd_append (nd_append (nd_append ?_ (boxes_unique hb) ?_) ?_ ?_) ?_ ?_
  · exact nd_map f.order_nodup (by simp)
  · simp [boxRoles]
  · exact nd_map f.occurrences_nodup (by simp)
  · intro x hx hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    simp [boxRoles] at hx
  · exact nd_map hg (by simp)
  · intro x hx hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    simp [boxRoles] at hx

/-- B1. The role list of the graph for any word has no repetitions. -/
theorem roles_nodup (w : List Bool) : (build w).roles.Nodup := by
  unfold build
  cases parse w with
  | none => decide
  | some f => exact f.roles_nodup

end Lax512824Proofs.GeoRoles
