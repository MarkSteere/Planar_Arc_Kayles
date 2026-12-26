import Lax512824Proofs.GeoRoles.Incidence
import Lax512824Proofs.GeoRoles.RoleUnique
import Lax512824Proofs.GeoRoles.LinkKinds

/-! Each gap contributes two arcs, one on either side of its midpoint.
An endpoint site is charged once for each time it serves as an end.
The midpoint is charged twice and its ordered pair identifies its gap. -/
namespace Lax512824Proofs.GeoRoles

theorem site_gap_count (gs : List (Site × Site)) (s : Site) :
    incidence (.site s) (gs.flatMap gapEdges) =
      (gs.map Prod.fst).count s + (gs.map Prod.snd).count s := by
  induction gs with
  | nil => simp [incidence]
  | cons g gs ih =>
    rw [List.flatMap_cons, incidence_append, ih]
    simp [gapEdges, incidence, List.count_cons]
    omega

private theorem mid_count (gs : List (Site × Site)) (a b : Site) :
    incidence (.mid a b) (gs.flatMap gapEdges) = 2 * gs.count (a,b) := by
  induction gs with
  | nil => simp [incidence]
  | cons g gs ih =>
    obtain ⟨x,y⟩ := g
    rw [List.flatMap_cons, incidence_append, ih]
    simp [gapEdges, incidence, List.count_cons]
    omega

theorem mid_gap_count (f : Matrix) (a b : Site) :
    incidence (.mid a b) (f.diagram.links.flatMap gapEdges) ≤ 2 := by
  have nd : f.diagram.links.Nodup :=
    gaps_flat_nodup f.order f.occurrences f.diagram.boxes f.occurrences_nodup
      (crossings_nodup f.order f.occurrences_nodup)
  rw [mid_count]
  exact Nat.mul_le_mul_left 2 (count_once nd (a,b))

theorem no_gap_src (f : Matrix) (s : Site) (h : ¬ GapSource s) :
    (f.diagram.links.map Prod.fst).count s = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro hs
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hs
  obtain ⟨o, _, ho⟩ := List.mem_flatMap.mp hg
  exact h (gap_kinds f.order f.diagram.boxes o g ho).1

theorem no_gap_dst (f : Matrix) (s : Site) (h : ¬ GapTarget s) :
    (f.diagram.links.map Prod.snd).count s = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro hs
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hs
  obtain ⟨o, _, ho⟩ := List.mem_flatMap.mp hg
  exact h (gap_kinds f.order f.diagram.boxes o g ho).2

/-- Read the outgoing half of a gap from a site. -/
theorem site_gap_out (gs : List (Site × Site)) (s : Site) (v : Role) :
    (.site s, v) ∈ gs.flatMap gapEdges ↔
      ∃ t, (s,t) ∈ gs ∧ v = .mid s t := by
  simp [List.mem_flatMap, gapEdges]
  constructor
  · rintro ⟨a,b,h,rfl,rfl⟩
    exact ⟨b,h,rfl⟩
  · rintro ⟨t,h,rfl⟩
    exact ⟨s,t,h,rfl,rfl⟩

/-- A midpoint has just the second half of its own gap as an exit. -/
theorem mid_gap_out (gs : List (Site × Site)) (a b : Site) (v : Role) :
    (.mid a b, v) ∈ gs.flatMap gapEdges ↔
      (a,b) ∈ gs ∧ v = .site b := by
  simp [List.mem_flatMap, gapEdges]
  constructor
  · rintro ⟨x,y,h,⟨rfl,rfl⟩,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨a,b,h,⟨rfl,rfl⟩,rfl⟩

end Lax512824Proofs.GeoRoles
