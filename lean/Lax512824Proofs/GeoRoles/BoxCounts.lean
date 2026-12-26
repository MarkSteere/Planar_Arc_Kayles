import Lax512824Proofs.GeoRoles.Incidence
import Lax512824Proofs.GeoRoles.RoleUnique
import Lax512824Proofs.GeoRoles.LinkKinds

/-! Only a box's own ten internal arcs contribute at its parts. The
external arcs that meet its four ports are counted with the gaps. -/
namespace Lax512824Proofs.GeoRoles

/-- Read the internal exits of one box directly from the part list. -/
theorem box_exit_iff (cs : List Box) (c : Box) (part : Part) (y : Role) :
    (.site (.box c part), y) ∈ cs.flatMap boxEdges ↔
      c ∈ cs ∧ ∃ dst, (part,dst) ∈ Part.edges ∧ y = .site (.box c dst) := by
  constructor
  · intro h
    obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨u,v⟩, hab, eq⟩ := List.mem_map.mp he
    cases eq
    exact ⟨hd, v, hab, rfl⟩
  · rintro ⟨hc, dst, hpq, rfl⟩
    exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨(part,dst),hpq,rfl⟩⟩

theorem no_box_count (cs : List Box) (x : Role) (h : ∀ c part, x ≠ .site (.box c part)) :
    incidence x (cs.flatMap boxEdges) = 0 := by
  unfold incidence
  apply Nat.add_eq_zero_iff.mpr
  constructor <;> apply List.count_eq_zero_of_not_mem <;> intro hx <;>
    obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hx <;>
    obtain ⟨c, _, he⟩ := List.mem_flatMap.mp hab <;>
    obtain ⟨⟨u,v⟩, _, rfl⟩ := List.mem_map.mp he <;>
    exact h _ _ rfl

private theorem box_total (cs : List Box) (c : Box) (part : Part) :
    incidence (.site (.box c part)) (cs.flatMap boxEdges) =
      cs.count c * incidence part Part.edges := by
  induction cs with
  | nil => simp [incidence]
  | cons d cs ih =>
    rw [List.flatMap_cons, incidence_append, ih, List.count_cons]
    simp only [beq_iff_eq]
    by_cases h : d = c
    · subst d
      rw [if_pos rfl, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      simp [incidence, boxEdges, Part.edges, List.count_cons]
    · rw [if_neg h, Nat.add_zero]
      simp [incidence, boxEdges, Part.edges, List.count_cons, h]

theorem box_count (f : Matrix) (c : Box) (part : Part) :
    incidence (.site (.box c part)) (f.diagram.boxes.flatMap boxEdges) ≤
      incidence part Part.edges := by
  have hc : f.diagram.boxes.Nodup := crossings_nodup f.order f.occurrences_nodup
  rw [box_total]
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (incidence part Part.edges) (count_once hc c)

end Lax512824Proofs.GeoRoles
