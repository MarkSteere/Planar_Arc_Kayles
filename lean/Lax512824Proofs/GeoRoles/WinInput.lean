import Lax512824Proofs.GeoRoles.InputRoles
import Lax512824Proofs.GeoRoles.WinDefs

/-! The marked-vertex game and the role game agree for every number of remaining turns. -/
namespace Lax512824Proofs.GeoRoles.WinnerReview
open Lax512824.Geography
open scoped Classical

private theorem same_vertex (w : List Bool) (i j : Fin (input w).n) :
    (vertexRoles w i).val = (vertexRoles w j).val ↔ i = j :=
  ⟨fun h => (vertexRoles w).injective (Subtype.ext h), by rintro rfl; rfl⟩

private theorem transfer (w : List Bool) (n : Nat) (i : Fin (input w).n)
    (seen : Finset (Fin (input w).n)) (s : List Role)
    (h : ∀ j, j ∈ seen ↔ (vertexRoles w j).val ∈ s) :
    WinningAfter (input w) n i seen ↔ winAfter (build w) n (vertexRoles w i).val s := by
  induction n generalizing i seen s with
  | zero => exact Iff.rfl
  | succ n ih =>
    have child (j : Fin (input w).n) :=
      ih j (insert j seen) ((vertexRoles w j).val :: s) (fun k => by
        rw [Finset.mem_insert, List.mem_cons, same_vertex, h])
    rw [WinningAfter,winAfter]
    constructor
    · rintro ⟨⟨i',j⟩,hm,hn⟩
      obtain ⟨_,hi,ha,hj⟩ := Finset.mem_filter.mp hm
      change i' = i at hi
      subst i'
      exact ⟨_,⟨(input_arc_iff w i j).mp ha, mt (h j).mpr hj⟩, mt (child j).mpr hn⟩
    · rintro ⟨y,⟨ha,hy⟩,hn⟩
      obtain ⟨j,hj⟩ := (vertexRoles w).surjective ⟨y,(arc_endpoints w _ ha).2⟩
      have he : (vertexRoles w j).val = y := congrArg Subtype.val hj
      rw [← he] at ha hy hn
      exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,
        (input_arc_iff w i j).mpr ha,mt (h j).mp hy⟩, mt (child j).mp hn⟩

theorem interface : ∀ w : List Bool,
  let x := (vertexRoles w (input w).start).val
  Winning (input w) ↔ wins (build w) x [x] := by
  intro w x
  apply transfer w
  intro i
  rw [Finset.mem_singleton, List.mem_singleton, same_vertex]

end Lax512824Proofs.GeoRoles.WinnerReview
