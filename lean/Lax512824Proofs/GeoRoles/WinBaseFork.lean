import Lax512824Proofs.GeoRoles.WinBase

/-! The two branch heads are exactly the exits from a fork. -/
namespace Lax512824Proofs.GeoRoles.WinnerReview
open Lax512824Proofs.GeoRoles.DrawingReview

private theorem not_in_sep (v : Nat) (l : List Occ) :
    .fork v ∉ separated .marker .between l ∧ .fork v ∉ separated .pick .skipLiteral l := by
  cases l <;> simp [separated]

private theorem head_step {a b x : Base} {xs : List Base} (h : x ∉ xs) :
    (x,b) ∈ steps (a :: xs) ↔ x = a ∧ xs.head? = some b := by
  cases xs with
  | nil => simp [steps]
  | cons d ds =>
    rw [show steps (a :: d :: ds) = (a,d) :: steps (d :: ds) from rfl,
      List.mem_cons, or_iff_left (fun ht => h (steps_mem ht).1)]
    simp [eq_comm]

private theorem fork_side (f : Matrix) (v u : Nat) (b : Base) (s : Bool) :
    (.fork v,b) ∈ steps ([Base.fork u] ++ f.branch u s ++ [Base.merge u]) ↔
      v = u ∧ (f.branch u s ++ [Base.merge u]).head? = some b := by
  have h : Base.fork v ∉ f.branch u s := by
    simp only [Matrix.branch]
    split <;> split <;> simp [fun l => (not_in_sep v l).1]
  simp only [List.cons_append, List.nil_append]
  rw [head_step (by simp [h]), Base.fork.injEq]

private theorem no_follow (f : Matrix) (v u : Nat) (b : Base) :
    (.fork v,b) ∉ steps ([Base.merge u] ++ bridgeList u ++ [f.following u]) := by
  unfold bridgeList
  split <;> simp [steps]

private theorem no_clause (f : Matrix) (v j : Nat) (b : Base) :
    (.fork v,b) ∉ f.clauseEdges j := by
  have h : Base.fork v ∉ f.choices j := by
    unfold Matrix.choices
    split
    · simp
    · split <;> simp [fun l => (not_in_sep v l).2]
  unfold Matrix.clauseEdges
  rw [List.mem_append, head_step h]
  split <;> simp [steps]

theorem fork_out (f : Matrix) {v : Nat} (hv : v ∈ f.variables) (z : Role) :
    (br (.fork v), z) ∈ f.diagram.arcs ↔ ∃ (s : Bool) (u : Base),
      (f.branch v s ++ [Base.merge v]).head? = some u ∧ z = br u := by
  rw [ordinary f (by simp)]
  constructor
  · rintro ⟨b,hb,rfl⟩
    rcases List.mem_append.mp hb with hr | hc
    · obtain ⟨u,_,hr⟩ := List.mem_flatMap.mp hr
      simp only [Matrix.ringEdges, List.mem_append, fork_side, no_follow, or_false] at hr
      rcases hr with ⟨rfl,h⟩ | ⟨rfl,h⟩
      · exact ⟨true,b,h,rfl⟩
      · exact ⟨false,b,h,rfl⟩
    · obtain ⟨j,_,hc⟩ := List.mem_flatMap.mp hc
      exact (no_clause f v j b hc).elim
  · rintro ⟨s,b,h,rfl⟩
    refine ⟨b,List.mem_append_left _ (List.mem_flatMap.mpr ⟨v,hv,?_⟩),rfl⟩
    simp only [Matrix.ringEdges, List.mem_append, fork_side, true_and]
    cases s
    · exact .inl (.inr h)
    · exact .inl (.inl h)

end Lax512824Proofs.GeoRoles.WinnerReview
