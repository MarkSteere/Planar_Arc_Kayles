import Lax512824Proofs.GeoRoles.RankDefs

/-! Ranks of the two endpoints of each return, and the crossing test. -/
namespace Lax512824Proofs.GeoRoles.DrawingReview

theorem rank_inj {r : Order} {a b : Base} (ha : a ∈ r) (hb : b ∈ r)
    (eq : r.idxOf a = r.idxOf b) : a = b := by
  have h := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
  simp only [eq, List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)] at h
  exact h.symm

private theorem rank_pos (f : Matrix) {o : Occ} (ho : o ∈ f.occurrences)
    (b : Base) (hne : b ≠ .fork 0) : 1 ≤ f.order.idxOf b := by
  have hc : o.col < 4 * f.rounds := by
    obtain ⟨j, _, hrow⟩ := List.mem_flatMap.mp ho
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hrow
    exact List.mem_range.mp (List.mem_filter.mp hc).1
  obtain ⟨n,hn⟩ : ∃ n, 2 * f.rounds = n + 1 := ⟨2 * f.rounds - 1, by omega⟩
  simp only [Matrix.order, Matrix.variables, hn, List.range_succ_eq_map,
    List.flatMap_cons, List.cons_append, List.idxOf_cons]
  have ne : (Base.fork 0 == b) = false := by simpa using Ne.symm hne
  simp [ne]

theorem a1 : ∀ f : Matrix, ∀ o ∈ f.occurrences,
  Base.pick o ∈ f.order ∧ Base.marker o ∈ f.order ∧
  1 ≤ leftRank f.order o ∧ leftRank f.order o < rightRank f.order o ∧
  rightRank f.order o < f.order.length := by
  intro f o ho
  have hp := f.pick_mem ho
  have hm := f.marker_mem ho
  have h₁ := rank_pos f ho (.pick o) (by simp)
  have h₂ := rank_pos f ho (.marker o) (by simp)
  have h₃ := List.idxOf_lt_length_iff.mpr hp
  have h₄ := List.idxOf_lt_length_iff.mpr hm
  have h₅ : f.order.idxOf (.pick o) ≠ f.order.idxOf (.marker o) := by
    intro he
    cases rank_inj hp hm he
  refine ⟨hp, hm, ?_⟩
  unfold leftRank rightRank
  omega

theorem a2 : ∀ f : Matrix, ∀ o ∈ f.occurrences, ∀ t ∈ f.occurrences, o ≠ t →
  [leftRank f.order o, rightRank f.order o,
   leftRank f.order t, rightRank f.order t].Nodup := by
  intro f o ho t ht hn
  obtain ⟨p, m, _, h, _⟩ := a1 f o ho
  obtain ⟨q, n, _, k, _⟩ := a1 f t ht
  have diff {a b : Base} (ha : a ∈ f.order) (hb : b ∈ f.order) (hne : a ≠ b) :
      f.order.idxOf a ≠ f.order.idxOf b := fun he => hne (rank_inj ha hb he)
  have h₁ := diff p q (by simp [hn])
  have h₂ := diff p n (by simp)
  have h₃ := diff m q (by simp)
  have h₄ := diff m n (by simp [hn])
  simp
  unfold leftRank rightRank at *
  omega

theorem box_iff : ∀ (f : Matrix) (v h : Occ),
  (⟨v,h⟩ : Box) ∈ f.diagram.boxes ↔
    v ∈ f.occurrences ∧ h ∈ f.occurrences ∧
    leftRank f.order v < leftRank f.order h ∧
    leftRank f.order h < rightRank f.order v ∧
    rightRank f.order v < rightRank f.order h := by
  intro f v h
  simp [Matrix.diagram, crossings, crosses, and_assoc]
  grind

end Lax512824Proofs.GeoRoles.DrawingReview
