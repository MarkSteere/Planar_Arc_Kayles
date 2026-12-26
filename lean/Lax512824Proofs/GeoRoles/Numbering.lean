import Lax512824Proofs.GeoRoles.ArcEnds
import Lax512824Proofs.GeoRoles.RoleUnique

/-!
The number of a role is its position in the printed list. The two directions
of this correspondence are computable. In particular the arc test cannot
lose an endpoint at the index just past the end of the list.
-/
namespace Lax512824Proofs.GeoRoles

abbrev ListedRole (w : List Bool) := {v : Role // v ∈ (build w).roles}

def number (w : List Bool) (v : ListedRole w) : Fin (build w).roles.length :=
  ⟨(build w).roles.idxOf v.val, List.idxOf_lt_length_iff.mpr v.property⟩

def roleAt (w : List Bool) (i : Fin (build w).roles.length) : ListedRole w :=
  ⟨(build w).roles[i.val], List.getElem_mem i.isLt⟩

theorem roleAt_number (w : List Bool) (v : ListedRole w) : roleAt w (number w v) = v :=
  Subtype.ext (List.getElem_idxOf (number w v).isLt)

theorem number_roleAt (w : List Bool) (i : Fin (build w).roles.length) :
    number w (roleAt w i) = i :=
  Fin.ext ((roles_nodup w).idxOf_getElem i.val i.isLt)

theorem numbered_in_range (w : List Bool) {e : Nat × Nat} (he : e ∈ (build w).numbered) :
    e.1 < (build w).roles.length ∧ e.2 < (build w).roles.length := by
  obtain ⟨ab, h, rfl⟩ := List.mem_map.mp he
  obtain ⟨ha, hb⟩ := arc_endpoints w ab h
  exact ⟨List.idxOf_lt_length_iff.mpr ha, List.idxOf_lt_length_iff.mpr hb⟩

/-- For every pair of vertex numbers, the arc test agrees with the role graph. -/
theorem numbered_iff (w : List Bool) (i j : Fin (build w).roles.length) :
    (i.val, j.val) ∈ (build w).numbered ↔
      ((roleAt w i).val, (roleAt w j).val) ∈ (build w).arcs := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, hab, eq⟩ := List.mem_map.mp h
    obtain ⟨ha, hb⟩ := arc_endpoints w (a,b) hab
    have hi : number w ⟨a,ha⟩ = i := Fin.ext (congrArg Prod.fst eq)
    have hj : number w ⟨b,hb⟩ = j := Fin.ext (congrArg Prod.snd eq)
    rw [← hi, ← hj, roleAt_number, roleAt_number]
    exact hab
  · intro h
    exact List.mem_map.mpr ⟨_, h, Prod.ext (congrArg Fin.val (number_roleAt w i))
      (congrArg Fin.val (number_roleAt w j))⟩

end Lax512824Proofs.GeoRoles
