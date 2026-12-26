import Lax512824Proofs.GeoRoles.WinBaseRowSrc
import Lax512824Proofs.GeoRoles.WinRowTools

/-! Exact exits of the clause selector, each literal pick and the
terminal square of an empty clause. -/
namespace Lax512824Proofs.GeoRoles.WinnerReview
open Lax512824Proofs.GeoRoles.DrawingReview

private theorem emit {f : Matrix} {j : Nat} (hj : j < max 1 f.count) {x y : Base}
    (h : (x,y) ∈ f.clauseEdges j) : (x,y) ∈ f.baseEdges :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,h⟩)

theorem clause_arc (f : Matrix) {j : Nat} (hj : j < max 1 f.count) (z : Role) :
    (br (.clause j),z) ∈ f.diagram.arcs ↔
      (∃ b bs, f.choices j = b :: bs ∧ z = br b) ∨ (j+1 < f.count ∧ z = br (.skipClause j)) := by
  rw [ordinary f (by simp)]
  constructor
  · rintro ⟨y,h,rfl⟩
    rcases row_clause_src h with ⟨bs,he⟩ | ⟨ht,rfl⟩
    · exact Or.inl ⟨y,bs,he,rfl⟩
    · exact Or.inr ⟨ht,rfl⟩
  · rintro (⟨b,bs,h,rfl⟩ | ⟨h,rfl⟩)
    · refine ⟨b,emit hj (List.mem_append_left _ ?_),rfl⟩
      rw [h]
      exact List.mem_cons_self
    · refine ⟨.skipClause j,emit hj (List.mem_append_right _ ?_),rfl⟩
      rw [if_pos h]
      exact List.mem_cons_self

theorem empty_arc (f : Matrix) (j : Nat) (z : Role) :
    (br (.empty j),z) ∉ f.diagram.arcs := by
  rw [ordinary f (by simp)]
  rintro ⟨_,h,_⟩
  exact row_empty_src h

/-- A pick with an outgoing gap labels an actual occurrence. -/
private theorem pick_row {f : Matrix} {o : Occ} {v : Site}
    (hg : (.base (.pick o), v) ∈ f.diagram.links) : o.row < f.count := by
  obtain ⟨t,ht,he⟩ := List.mem_flatMap.mp hg
  obtain ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,hab,eq⟩ := List.mem_map.mp he
  change (b,c) = (Site.base (.pick o), v) at eq
  cases eq
  have h : (a, Site.base (.pick o)) ∈ passages f.order f.diagram.boxes t :=
    (steps_mem hab).1
  have hot : o = t := by
    simp only [passages, List.mem_append, List.mem_singleton, or_assoc] at h
    rcases h with h | h | h | h | h
    · exact Base.pick.inj (Site.base.inj (Prod.mk.inj h).2)
    · split at h <;> simp [orderedLeg, List.mem_flatMap] at h
    · cases h
    · split at h <;> simp [orderedLeg, List.mem_flatMap] at h
    · cases h
  obtain ⟨j,hj,hr⟩ := List.mem_flatMap.mp ht
  rw [hot, occurrence_row_eq hr]
  exact List.mem_range.mp hj

private theorem after_pick {x y : Base} {p s : List Base}
    (hnd : (p ++ x :: s).Nodup) (h : (x,y) ∈ steps (p ++ x :: s)) : ∃ bs, s = y :: bs := by
  induction p with
  | nil =>
    cases s with
    | nil => cases h
    | cons a s =>
      change (x,y) ∈ (x,a) :: steps (a :: s) at h
      rcases List.mem_cons.mp h with h | h
      · exact ⟨s, by rw [(Prod.mk.inj h).2]⟩
      · exact ((List.nodup_cons.mp hnd).1 (steps_mem h).1).elim
  | cons a p ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hnd
    have hne : x ≠ a := by rintro rfl; exact ha (by simp)
    apply ih hn
    cases p with
    | nil => exact (List.mem_cons.mp h).resolve_left fun e => hne (Prod.mk.inj e).1
    | cons b p => exact (List.mem_cons.mp h).resolve_left fun e => hne (Prod.mk.inj e).1

theorem pick_arc (f : Matrix) {o : Occ} {v : Site}
    (hg : (.base (.pick o), v) ∈ f.diagram.links) {p s : List Base}
    (he : f.choices o.row = p ++ .pick o :: s) (z : Role) :
    (br (.pick o),z) ∈ f.diagram.arcs ↔
      z = .mid (.base (.pick o)) v ∨ (∃ b bs, s = b :: bs ∧ z = br b) := by
  have hj := pick_row hg
  rw [from_base, source_arc f hg, or_comm]
  apply or_congr_right
  constructor
  · rintro ⟨b,hb,rfl⟩
    have h := row_pick_src hb
    have hn := literal_nodup f hj
    rw [he] at h hn
    have hs : (.pick o,b) ∈ steps (p ++ .pick o :: s) := by
      cases p <;> exact (List.mem_cons.mp h).resolve_left (by simp)
    obtain ⟨bs,eq⟩ := after_pick hn hs
    exact ⟨b,bs,eq,rfl⟩
  · rintro ⟨b,bs,rfl,rfl⟩
    refine ⟨b,emit (j := o.row) (by omega) (List.mem_append_left _ ?_),rfl⟩
    rw [he]
    exact row_step (p := .clause o.row :: p)

end Lax512824Proofs.GeoRoles.WinnerReview
