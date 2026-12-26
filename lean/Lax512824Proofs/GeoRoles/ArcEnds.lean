import Lax512824Proofs.GeoRoles.BaseEnds

/-!
Membership of endpoints is checked before numbering. In particular every
gap is made from two consecutive passages of a single return. Its endpoints
are the exit of one passage and the entrance of the next.
-/
namespace Lax512824Proofs.GeoRoles

namespace Diagram

theorem has_base (g : Diagram) {b : Base} (hb : b ∈ g.order) :
    Role.site (.base b) ∈ g.roles :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨b, hb, rfl⟩)))

theorem has_box (g : Diagram) {c : Box} (hc : c ∈ g.boxes) (part : Part) :
    Role.site (.box c part) ∈ g.roles := by
  have h : part ∈ Part.all := by cases part <;> decide
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨part, h, rfl⟩⟩)))

theorem has_bend (g : Diagram) {o : Occ} (ho : o ∈ g.occurrences) :
    Role.site (.bend o) ∈ g.roles :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨o, ho, rfl⟩))

theorem has_mid (g : Diagram) {ab : Site × Site} (h : ab ∈ g.links) :
    Role.mid ab.1 ab.2 ∈ g.roles :=
  List.mem_append_right _ (List.mem_map.mpr ⟨ab, h, rfl⟩)

private theorem leg_ends (g : Diagram) {p : Passage} {forward : Bool}
    {keep : Box → Bool} {key : Box → Nat} {enter leave : Part}
    (hp : p ∈ orderedLeg g.order forward (g.boxes.filter keep) key enter leave) :
    Role.site p.1 ∈ g.roles ∧ Role.site p.2 ∈ g.roles := by
  obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  have hbox := (List.mem_filter.mp (List.mem_filter.mp hc).1).1
  exact ⟨g.has_box hbox enter, g.has_box hbox leave⟩

end Diagram

namespace Matrix

theorem passage_ends (f : Matrix) {o : Occ} (ho : o ∈ f.occurrences) {p : Passage}
    (hp : p ∈ passages f.order f.diagram.boxes o) :
    Role.site p.1 ∈ f.diagram.roles ∧ Role.site p.2 ∈ f.diagram.roles := by
  simp only [passages, List.mem_append, List.mem_singleton, or_assoc] at hp
  rcases hp with rfl | h | rfl | h | rfl
  · exact ⟨f.diagram.has_base (f.pick_mem ho), f.diagram.has_base (f.pick_mem ho)⟩
  · split at h <;> exact f.diagram.leg_ends h
  · exact ⟨f.diagram.has_bend ho, f.diagram.has_bend ho⟩
  · split at h <;> exact f.diagram.leg_ends h
  · exact ⟨f.diagram.has_base (f.marker_mem ho), f.diagram.has_base (f.marker_mem ho)⟩

theorem link_ends (f : Matrix) {ab : Site × Site} (h : ab ∈ f.diagram.links) :
    Role.site ab.1 ∈ f.diagram.roles ∧ Role.site ab.2 ∈ f.diagram.roles := by
  obtain ⟨o, ho, hab⟩ := List.mem_flatMap.mp h
  obtain ⟨_, hs, rfl⟩ := List.mem_map.mp hab
  obtain ⟨h₁, h₂⟩ := steps_mem hs
  exact ⟨(f.passage_ends ho h₁).2, (f.passage_ends ho h₂).1⟩

theorem arc_ends (f : Matrix) {e : Role × Role} (he : e ∈ f.diagram.arcs) :
    e.1 ∈ f.diagram.roles ∧ e.2 ∈ f.diagram.roles := by
  simp only [Diagram.arcs, List.mem_append, or_assoc] at he
  rcases he with hb | hc | hm
  · obtain ⟨_, hab, rfl⟩ := List.mem_map.mp hb
    exact ⟨f.diagram.has_base (f.base_ends hab).1, f.diagram.has_base (f.base_ends hab).2⟩
  · obtain ⟨c, hbox, hed⟩ := List.mem_flatMap.mp hc
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hed
    exact ⟨f.diagram.has_box hbox _, f.diagram.has_box hbox _⟩
  · obtain ⟨ab, hlink, hed⟩ := List.mem_flatMap.mp hm
    have hmid := f.diagram.has_mid hlink
    obtain ⟨ha, hb⟩ := f.link_ends hlink
    simp only [gapEdges, List.mem_cons, List.not_mem_nil, or_false] at hed
    rcases hed with rfl | rfl
    · exact ⟨ha, hmid⟩
    · exact ⟨hmid, hb⟩

end Matrix

/-- B2. Every arc emitted on any word has both endpoints in the role list. -/
theorem arc_endpoints (w : List Bool) :
    ∀ e ∈ (build w).arcs, e.1 ∈ (build w).roles ∧ e.2 ∈ (build w).roles := by
  unfold build
  cases parse w with
  | none => simp [invalid, Diagram.arcs, Diagram.roles]
  | some f => exact fun _ he => f.arc_ends he

end Lax512824Proofs.GeoRoles
