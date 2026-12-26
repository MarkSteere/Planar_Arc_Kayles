import Lax512824Proofs.GeoRoles.UniqueLists

/-!
A gap starts at the exit site of its first passage. These sites are
distinct on each return. Each site also determines the occurrence
whose return uses it, so gaps of different returns cannot coincide.
-/
namespace Lax512824Proofs.GeoRoles

/-- A box contributes at most once, in the block for its own key. -/
private theorem leg_unique (r : Order) (forward : Bool) (cs : List Box)
    (key : Box → Nat) (enter leave : Part) (hc : cs.Nodup) :
    ((orderedLeg r forward cs key enter leave).map Prod.snd).Nodup := by
  have hs : (if forward then List.range r.length else (List.range r.length).reverse).Nodup := by
    split
    · exact List.nodup_range
    · exact List.pairwise_reverse.mpr (List.Pairwise.imp (fun h => Ne.symm h) List.nodup_range)
  unfold orderedLeg
  rw [List.map_flatMap]
  refine nd_flat hs ?_ ?_
  · intro k _
    rw [List.map_map]
    exact nd_map (nd_filter hc) (fun a b h => by simpa using h)
  · intro i _ j _ x hx hy
    simp only [List.map_map, List.mem_map, List.mem_filter, beq_iff_eq, Function.comp_apply] at hx hy
    obtain ⟨a, ⟨_, ha⟩, rfl⟩ := hx
    obtain ⟨b, ⟨_, hb⟩, h⟩ := hy
    cases h
    exact ha.symm.trans hb

private theorem leg_exit {r : Order} {forward : Bool} {cs : List Box}
    {key : Box → Nat} {enter leave : Part} {s : Site}
    (h : s ∈ (orderedLeg r forward cs key enter leave).map Prod.snd) :
    ∃ c ∈ cs, s = .box c leave := by
  simp only [orderedLeg, List.map_flatMap, List.map_map, List.mem_flatMap,
             List.mem_map, List.mem_filter, Function.comp_apply] at h
  obtain ⟨_, _, c, ⟨hc, _⟩, rfl⟩ := h
  exact ⟨c,hc,rfl⟩

/-- The horizontal exits g and vertical exits h are different even in the same box. -/
private theorem pass_unique (r : Order) (cs : List Box) (o : Occ) (hc : cs.Nodup) :
    ((passages r cs o).map Prod.snd).Nodup := by
  simp only [passages, List.map_append, List.map_cons, List.map_nil]
  split <;>
    simp only [List.nodup_append, List.mem_append, List.mem_singleton, List.nodup_cons,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, true_and,
      leg_unique r _ _ _ _ _ (List.Pairwise.filter _ hc)] <;> grind [leg_exit]

/-- Read the occurrence from a passage exit, using the appropriate leg of the box. -/
private def exitOwner : Site → Option Occ
  | .bend o | .base (.pick o) | .base (.marker o) => some o
  | .box c .g => some c.horiz
  | .box c .h => some c.vert
  | _ => none

private theorem pass_owner (r : Order) (cs : List Box) (o : Occ) (s : Site)
    (hs : s ∈ (passages r cs o).map Prod.snd) : exitOwner s = some o := by
  simp only [passages, List.map_append, List.map_cons, List.map_nil,
             List.mem_append, List.mem_singleton] at hs
  split at hs <;>
    rcases hs with (((rfl | h₁) | rfl) | h₂) | rfl <;>
    first
    | rfl
    | obtain ⟨c, h, rfl⟩ := leg_exit h₁
      simp [exitOwner, (beq_iff_eq.mp (List.mem_filter.mp h).2)]
    | obtain ⟨c, h, rfl⟩ := leg_exit h₂
      simp [exitOwner, (beq_iff_eq.mp (List.mem_filter.mp h).2)]

/-- The final passage has no next gap. All the preceding exits start gaps. -/
private theorem gap_starts (r : Order) (cs : List Box) (o : Occ) :
    ((gaps r cs o).map Prod.fst).Sublist ((passages r cs o).map Prod.snd) := by
  unfold gaps steps
  rw [List.map_map]
  change (List.map (Prod.snd ∘ Prod.fst) _).Sublist _
  rw [← List.map_map, List.zip_eq_zip_take_min, List.map_fst_zip (by simp)]
  exact List.Sublist.map _ (List.take_sublist _ _)

theorem gaps_flat_nodup (r : Order) (os : List Occ) (cs : List Box)
    (ho : os.Nodup) (hc : cs.Nodup) : (os.flatMap (gaps r cs)).Nodup := by
  have distinct : ((os.flatMap (gaps r cs)).map Prod.fst).Nodup := by
    rw [List.map_flatMap]
    refine nd_flat ho ?_ ?_
    · intro o _
      exact List.Nodup.sublist (gap_starts r cs o) (pass_unique r cs o hc)
    · intro o _ o' _ x h h'
      have a := pass_owner r cs o x ((gap_starts r cs o).subset h)
      have b := pass_owner r cs o' x ((gap_starts r cs o').subset h')
      exact Option.some.inj (a.symm.trans b)
  exact List.Pairwise.imp (fun h e => h (congrArg Prod.fst e)) (List.pairwise_map.mp distinct)

end Lax512824Proofs.GeoRoles
