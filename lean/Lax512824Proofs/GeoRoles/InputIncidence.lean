import Lax512824Proofs.GeoRoles.InputRoles
import Lax512824Proofs.GeoRoles.Incidence

/-! Bound the two finite sets of neighbors separately. A neighbor maps
injectively to its directed arc. The number of distinct arcs cannot exceed
the length of the list that emits them, even if that list repeats an arc. -/
namespace Lax512824Proofs.GeoRoles
open Lax512824.Geography

private theorem end_bound {α : Type} (s : Finset α) (x : Role)
    (es : List (Role × Role)) (side : Role × Role → Role)
    (embed : α → Role × Role) (inj : Function.Injective embed)
    (mem : ∀ a ∈ s, embed a ∈ es) (fix : ∀ a, side (embed a) = x) :
    s.card ≤ (es.map side).count x := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  refine Nat.le_trans ?_ (List.toFinset_card_le _)
  refine Finset.card_le_card_of_injOn embed ?_ inj.injOn
  intro a ha
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem a ha, by simp [fix]⟩)

/-- Count the heads of incoming arcs and the tails of outgoing arcs.
Even if both orientations occur, they contribute separately. -/
theorem input_incidence (w : List Bool) (i : Fin (input w).n) :
    indegree (input w) i + outdegree (input w) i ≤
      incidence (vertexRoles w i).val (build w).arcs := by
  classical
  let label := fun j => (vertexRoles w j).val
  have hi : Function.Injective label := fun _ _ h =>
    (vertexRoles w).injective (Subtype.ext h)
  unfold indegree outdegree incidence
  rw [Nat.add_comm ((List.map Prod.fst _).count _)]
  apply Nat.add_le_add
  · refine end_bound _ _ _ _ (fun j => (label j, label i)) ?_ ?_ (fun _ => rfl)
    · exact fun _ _ h => hi (congrArg Prod.fst h)
    · exact fun j hj => (input_arc_iff w j i).mp (Finset.mem_filter.mp hj).2
  · refine end_bound _ _ _ _ (fun j => (label i, label j)) ?_ ?_ (fun _ => rfl)
    · exact fun _ _ h => hi (congrArg Prod.snd h)
    · exact fun j hj => (input_arc_iff w i j).mp (Finset.mem_filter.mp hj).2

end Lax512824Proofs.GeoRoles
