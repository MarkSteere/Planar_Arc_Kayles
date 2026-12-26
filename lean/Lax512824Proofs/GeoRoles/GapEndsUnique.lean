import Lax512824Proofs.GeoRoles.RoleUnique

/-!
A source of a gap is the exit of the preceding passage. A target is
the entrance of the next passage. For either choice, a site determines
its return, and the rank scan visits that site at most once.
-/
namespace Lax512824Proofs.GeoRoles

private def port (target : Bool) (p : Passage) : Site :=
  if target then p.1 else p.2

private theorem ports_on_leg (target : Bool) (r : Order) (forward : Bool)
    (cs : List Box) (key : Box → Nat) (enter leave : Part) (hc : cs.Nodup) :
    ((orderedLeg r forward cs key enter leave).map (port target)).Nodup := by
  have hs : (if forward then List.range r.length else (List.range r.length).reverse).Nodup := by
    split
    · exact List.nodup_range
    · exact List.pairwise_reverse.mpr (List.Pairwise.imp (fun h => Ne.symm h) List.nodup_range)
  unfold orderedLeg
  rw [List.map_flatMap]
  refine nd_flat hs ?_ ?_
  · intro k _
    rw [List.map_map]
    exact nd_map (nd_filter hc) (fun a b h => by cases target <;> simpa [port] using h)
  · intro i _ j _ x hx hy
    simp only [List.map_map, List.mem_map, List.mem_filter, beq_iff_eq, Function.comp_apply] at hx hy
    obtain ⟨a, ⟨_, ha⟩, rfl⟩ := hx
    obtain ⟨b, ⟨_, hb⟩, h⟩ := hy
    have eq : b = a := by cases target <;> simpa [port] using h
    subst b
    exact ha.symm.trans hb

private theorem port_of_leg {target : Bool} {r : Order} {forward : Bool} {cs : List Box}
    {key : Box → Nat} {enter leave : Part} {s : Site}
    (h : s ∈ (orderedLeg r forward cs key enter leave).map (port target)) :
    ∃ c ∈ cs, s = .box c (if target then enter else leave) := by
  simp only [orderedLeg, List.map_flatMap, List.map_map, List.mem_flatMap,
             List.mem_map, List.mem_filter, Function.comp_apply] at h
  obtain ⟨_, _, c, ⟨hc, _⟩, rfl⟩ := h
  exact ⟨c,hc,by cases target <;> rfl⟩

private theorem ports_on_return (target : Bool) (r : Order) (cs : List Box)
    (o : Occ) (hc : cs.Nodup) :
    ((passages r cs o).map (port target)).Nodup := by
  simp only [passages, List.map_append, List.map_cons, List.map_nil]
  have same (s : Site) : port target (s,s) = s := by cases target <;> rfl
  split <;>
    simp only [same, List.nodup_append, List.mem_append, List.mem_singleton, List.nodup_cons,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, true_and,
      ports_on_leg target r _ _ _ _ _ (List.Pairwise.filter _ hc)] <;> grind [port_of_leg]

private def returnOf : Site → Option Occ
  | .bend o | .base (.pick o) | .base (.marker o) => some o
  | .box c .a | .box c .g => some c.horiz
  | .box c .b | .box c .h => some c.vert
  | _ => none

private theorem port_return (target : Bool) (r : Order) (cs : List Box) (o : Occ)
    (s : Site) (hs : s ∈ (passages r cs o).map (port target)) : returnOf s = some o := by
  simp only [passages, List.map_append, List.map_cons, List.map_nil,
             List.mem_append, List.mem_singleton] at hs
  split at hs <;>
    rcases hs with (((rfl | h₁) | rfl) | h₂) | rfl <;>
    first
    | cases target <;> rfl
    | obtain ⟨c, h, rfl⟩ := port_of_leg h₁
      cases target <;> simp [returnOf, (beq_iff_eq.mp (List.mem_filter.mp h).2)]
    | obtain ⟨c, h, rfl⟩ := port_of_leg h₂
      cases target <;> simp [returnOf, (beq_iff_eq.mp (List.mem_filter.mp h).2)]

private theorem gap_ports (target : Bool) (r : Order) (cs : List Box) (o : Occ) :
    ((gaps r cs o).map (port (!target))).Sublist ((passages r cs o).map (port target)) := by
  unfold gaps steps
  rw [List.map_map]
  cases target
  · change (List.map (Prod.snd ∘ Prod.fst) _).Sublist _
    rw [← List.map_map, List.zip_eq_zip_take_min, List.map_fst_zip (by simp)]
    exact List.Sublist.map _ (List.take_sublist _ _)
  · change (List.map (Prod.fst ∘ Prod.snd) _).Sublist _
    rw [← List.map_map, List.map_snd_zip (by simp)]
    exact List.Sublist.map _ (List.tail_sublist _)

private theorem ends_unique (f : Matrix) (target : Bool) :
    (f.diagram.links.map (port (!target))).Nodup := by
  have hc : f.diagram.boxes.Nodup := crossings_nodup f.order f.occurrences_nodup
  change ((f.occurrences.flatMap (gaps f.order f.diagram.boxes)).map _).Nodup
  rw [List.map_flatMap]
  refine nd_flat f.occurrences_nodup ?_ ?_
  · intro o _
    exact List.Nodup.sublist (gap_ports target _ _ o) (ports_on_return target _ _ o hc)
  · intro o _ o' _ x h h'
    have a := port_return target _ _ o x ((gap_ports target _ _ o).subset h)
    have b := port_return target _ _ o' x ((gap_ports target _ _ o').subset h')
    exact Option.some.inj (a.symm.trans b)

theorem gap_sources_unique (f : Matrix) : (f.diagram.links.map Prod.fst).Nodup :=
  ends_unique f false

theorem gap_targets_unique (f : Matrix) : (f.diagram.links.map Prod.snd).Nodup :=
  ends_unique f true

end Lax512824Proofs.GeoRoles
