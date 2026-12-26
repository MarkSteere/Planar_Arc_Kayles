import Lax512824Proofs.GeoRoles.PrintSelectListed
import Lax512824Proofs.GeoRoles.PrintSelectOrder

/-! A base arc from a pick leads to the skip vertex for the next occupied column.
The return from that pick begins with a gap, so its first arc lies outside the base graph. -/
namespace Lax512824Proofs.GeoRoles.PrinterProof
open Lax512824Proofs.GeoRoles.Printer Lax512824Proofs.GeoRoles.WinnerReview

private theorem no_col_iff (f : Matrix) (o t : Occ) :
    noColBetween f o t = true ↔
      ∀ u ∈ f.row o.row, ¬ (o.col < u.col ∧ u.col < t.col) := by
  simp only [noColBetween, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h u hu he
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hu
    obtain ⟨hm,hb⟩ := List.mem_filter.mp hc
    exact h ⟨c,hm,he,hb⟩
  · rintro h ⟨c,hc,he,hb⟩
    exact h ⟨o.row,c⟩ (List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,hb⟩,rfl⟩) he

private theorem pick_skip (o : Occ) (y : Base) (xs : List Occ) :
    (Base.pick o, y) ∈ steps (separated .pick .skipLiteral xs) ↔
      ∃ t, y = .skipLiteral t ∧ (o,t) ∈ steps xs := by
  induction xs with
  | nil => simp [separated, steps]
  | cons a xs ih =>
    cases xs with
    | nil => simp [separated, steps]
    | cons b xs =>
      change (Base.pick o, y) ∈ (Base.pick a,Base.skipLiteral b) ::
        (Base.skipLiteral b, Base.pick b) :: steps (separated .pick .skipLiteral (b :: xs)) ↔
        ∃ t, y = .skipLiteral t ∧ (o,t) ∈ (a,b) :: steps (b :: xs)
      simp only [List.mem_cons, Prod.mk.injEq, Base.pick.injEq, reduceCtorEq, false_and,
        false_or, ih, and_or_left, exists_or]
      apply or_congr_left
      constructor
      · rintro ⟨ha,hb⟩
        exact ⟨b,hb,ha,rfl⟩
      · rintro ⟨_,hb,ha,rfl⟩
        exact ⟨ha,hb⟩

private theorem pick_adj {f : Matrix} {o : Occ} (ho : SelectorInfo f (.pick o)) (y : Base) :
    (Base.pick o, y) ∈ f.baseEdges ↔
      ∃ t, y = .skipLiteral t ∧ (o,t) ∈ steps (f.row o.row) := by
  obtain ⟨hj,hm⟩ := ho
  have hc : f.count ≠ 0 := by omega
  have he : f.choices o.row = separated .pick .skipLiteral (f.row o.row) := by
    cases hr : f.row o.row with
    | nil => rw [hr] at hm; cases hm
    | cons => simp [Matrix.choices, hc, hr]
  rw [← pick_skip, ← he]
  constructor
  · intro h
    have ht := row_pick_src h
    cases hr : f.choices o.row with
    | nil => rw [hr] at ht; cases ht
    | cons a xs =>
      rw [hr] at ht
      exact (List.mem_cons.mp ht).resolve_left (by simp)
  · intro h
    apply row_edge hj
    cases hr : f.choices o.row with
    | nil => rw [hr] at h; cases h
    | cons a xs =>
      rw [hr] at h
      exact List.mem_cons_of_mem _ h

theorem select_pick {f : Matrix} {o : Occ} {y : Base}
    (ho : SelectorInfo f (.pick o)) (hy : SelectorInfo f y) :
    baseEdge f (.pick o) y = true ↔ (Base.pick o,y) ∈ f.baseEdges := by
  rw [pick_adj ho]
  cases y <;> simp [baseEdge]
  rename_i t
  constructor
  · rintro ⟨⟨hr,hlt⟩,hn⟩
    have ht : t ∈ f.row o.row := by rw [hr]; exact hy.1
    exact (step_iff_between (k := Occ.col) (increasing_row f o.row) ho.2 ht).mpr
      ⟨hlt, (no_col_iff f o t).mp hn⟩
  · intro h
    have ht : t ∈ f.row o.row := (steps_mem h).2
    have hrow := occurrence_row_eq ht
    have hp := (step_iff_between (k := Occ.col) (increasing_row f o.row) ho.2 ht).mp h
    exact ⟨⟨hrow.symm,hp.1⟩,(no_col_iff f o t).mpr hp.2⟩

end Lax512824Proofs.GeoRoles.PrinterProof
