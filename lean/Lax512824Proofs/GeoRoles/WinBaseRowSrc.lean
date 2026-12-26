import Lax512824Proofs.GeoRoles.WinBase

/-! A clause role starts a base arc only in its own row. In particular,
the last bridge can lead into clause zero but cannot start there. -/
namespace Lax512824Proofs.GeoRoles.WinnerReview

private def rowOf : Base → Option Nat
  | .clause j | .skipClause j | .empty j => some j
  | .pick o | .skipLiteral o => some o.row
  | _ => none

private theorem in_branch {f : Matrix} {x : Base} {v : Nat} {s : Bool}
    (h : x ∈ f.branch v s) : rowOf x = none := by
  simp [Matrix.branch] at h
  rcases h with ⟨_,rfl⟩ | h
  · rfl
  split at h
  · obtain rfl := List.mem_singleton.mp h
    rfl
  generalize List.filter _ _ = l at h
  cases l with
  | nil => cases h
  | cons a t =>
    simp [separated] at h
    rcases h with rfl | ⟨_,_,rfl | rfl⟩ <;> rfl

private theorem ring_src {f : Matrix} {x y : Base} {v : Nat}
    (h : (x,y) ∈ f.ringEdges v) : rowOf x = none := by
  have side (s : Bool) (hs : (x,y) ∈ steps ([Base.fork v] ++ f.branch v s ++ [.merge v])) :
      rowOf x = none := by
    have hx := (steps_mem hs).1
    simp at hx
    rcases hx with rfl | hb | rfl
    · rfl
    · exact in_branch hb
    · rfl
  simp only [Matrix.ringEdges, List.mem_append, or_assoc] at h
  rcases h with hh | hh | hh
  · exact side true hh
  · exact side false hh
  · unfold bridgeList at hh
    split at hh <;> simp [steps] at hh
    · rcases hh with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl
    · obtain ⟨rfl,_⟩ := hh
      rfl

private theorem choice_src {f : Matrix} {x : Base} {j : Nat}
    (h : x ∈ f.choices j) : (rowOf x = some j ∧ x ≠ .clause j) ∧
      (∀ i, x = .empty i → f.choices j = [.empty i]) := by
  unfold Matrix.choices at h ⊢
  split at h
  · cases h
  rename_i hcount
  rw [if_neg hcount]
  split at h
  · rename_i hempty
    rw [if_pos hempty]
    obtain rfl := List.mem_singleton.mp h
    simp [rowOf]
  cases he : f.row j with
  | nil => rw [he] at h; cases h
  | cons a t =>
    rw [he] at h
    have hrow (o : Occ) (ho : o ∈ a :: t) : o.row = j := by
      rw [← he] at ho
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ho
      rfl
    simp [separated] at h
    rcases h with rfl | ⟨o,ho,rfl | rfl⟩
    · simp [rowOf,hrow a (by simp)]
    · simp [rowOf,hrow o (by simp [ho])]
    · simp [rowOf,hrow o (by simp [ho])]

private theorem locate {f : Matrix} {x y : Base} {j : Nat}
    (hx : rowOf x = some j) (h : (x,y) ∈ f.baseEdges) : (x,y) ∈ f.clauseEdges j := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨v,_,he⟩ := List.mem_flatMap.mp h
    have e := (ring_src he).symm.trans hx
    contradiction
  obtain ⟨i,_,he⟩ := List.mem_flatMap.mp h
  have hi : rowOf x = some i := by
    rcases List.mem_append.mp he with h | h
    · rcases List.mem_cons.mp (steps_mem h).1 with hh | hm
      · exact congrArg rowOf hh
      · exact (choice_src hm).1.1
    · split at h
      · simp [steps] at h
        rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl
      · cases h
  rw [← Option.some.inj (hi.symm.trans hx)]
  exact he

theorem row_clause_src {f : Matrix} {y : Base} {j : Nat}
    (h : (.clause j,y) ∈ f.baseEdges) :
    (∃ bs, f.choices j = y :: bs) ∨ (j+1 < f.count ∧ y = .skipClause j) := by
  have hh := locate (j := j) rfl h
  rcases List.mem_append.mp hh with h | h
  · left
    cases he : f.choices j with
    | nil => simp [he,steps] at h
    | cons a t =>
      rw [he] at h
      change (Base.clause j,y) ∈ (Base.clause j,a) :: steps (a :: t) at h
      rcases List.mem_cons.mp h with h | h
      · exact ⟨t, by rw [(Prod.mk.inj h).2]⟩
      · have hm : Base.clause j ∈ f.choices j := by rw [he]; exact (steps_mem h).1
        exact ((choice_src hm).1.2 rfl).elim
  · right
    split at h
    · simp [steps] at h
      exact ⟨by assumption, h⟩
    · cases h

theorem row_pick_src {f : Matrix} {y : Base} {o : Occ}
    (h : (.pick o,y) ∈ f.baseEdges) : (.pick o,y) ∈ steps (.clause o.row :: f.choices o.row) := by
  rcases List.mem_append.mp (locate (j := o.row) rfl h) with h | h
  · exact h
  · split at h <;> simp [steps] at h

theorem row_empty_src {f : Matrix} {y : Base} {j : Nat} :
    (.empty j,y) ∉ f.baseEdges := by
  intro h
  rcases List.mem_append.mp (locate (j := j) rfl h) with h | h
  · have hm : Base.empty j ∈ f.choices j :=
      (List.mem_cons.mp (steps_mem h).1).resolve_left (by simp)
    rw [(choice_src hm).2 j rfl] at h
    simp [steps] at h
  · split at h <;> simp [steps] at h

end Lax512824Proofs.GeoRoles.WinnerReview
