import Lax512824Proofs.GeoRoles.WinTools
import Lax512824Proofs.GeoRoles.Incidence

/-! Count outgoing base steps. Only forks and clause selectors have a second slot. -/
namespace Lax512824Proofs.GeoRoles.WinnerReview

private def out (x : Base) (es : List (Base × Base)) := (es.map Prod.fst).count x

private theorem out_add (x : Base) (es fs : List (Base × Base)) :
    out x (es ++ fs) = out x es + out x fs := by simp [out]

private theorem out_path (x z : Base) (l : List Base) :
    out x (steps (l ++ [z])) = l.count x := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have eq : ∃ a t, l ++ [z] = a :: t := by
      cases l <;> simp
    obtain ⟨a,t,h⟩ := eq
    rw [h] at ih
    simp only [List.cons_append, h]
    change out x ([(b,a)] ++ steps (a :: t)) = ([b] ++ l).count x
    rw [out_add, ih, List.count_append]
    rfl

private theorem out_seg (x a : Base) (l : List Base) :
    out x (steps (a :: l)) ≤ (a :: l).count x := by
  induction l generalizing a with
  | nil => exact Nat.zero_le _
  | cons b l ih =>
    change out x ([(a,b)] ++ steps (b :: l)) ≤ ([a] ++ b :: l).count x
    rw [out_add, List.count_append]
    exact Nat.add_le_add_left (ih b) _

private def front (f : Matrix) (v : Nat) : List Base :=
  [.fork v] ++ f.branch v true ++ [.merge v] ++ bridgeList v

theorem base_unique (f : Matrix) {x y z : Base}
    (nf : ∀ v, x ≠ .fork v) (nc : ∀ j, x ≠ .clause j)
    (ha : (x,y) ∈ f.baseEdges) (hb : (x,z) ∈ f.baseEdges) : y = z := by
  have rings (l : List Nat) : out x (l.flatMap f.ringEdges) =
      (l.flatMap (front f)).count x + (l.flatMap (fun v => f.branch v false)).count x := by
    induction l with
    | nil => rfl
    | cons v l ih =>
      have h : [Base.fork v].count x = 0 := List.count_eq_zero_of_not_mem (by simp [nf])
      simp only [List.flatMap_cons, out_add, ih, Matrix.ringEdges, out_path, front,
        List.count_append, h]
      omega
  have clauses (l : List Nat) : out x (l.flatMap f.clauseEdges) ≤
      (l.flatMap f.block).count x := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons j l ih =>
      simp only [List.flatMap_cons, out_add, List.count_append]
      refine Nat.add_le_add ?_ ih
      have h : [Base.clause j].count x = 0 := List.count_eq_zero_of_not_mem (by simp [nc])
      unfold Matrix.clauseEdges Matrix.block
      rw [out_add, List.count_append, List.count_append]
      have h₁ := out_seg x (.clause j) (f.choices j)
      change _ ≤ ([Base.clause j] ++ f.choices j).count x at h₁
      rw [List.count_append] at h₁
      split
      · change _ + out x (steps ([Base.clause j, .skipClause j] ++ [.clause (j+1)])) ≤ _
        rw [out_path]
        change _ + ([Base.clause j] ++ [Base.skipClause j]).count x ≤ _
        rw [List.count_append]
        omega
      · exact Nat.add_le_add h₁ (Nat.le_refl _)
  have bound : out x f.baseEdges ≤ 1 := by
    have hn := count_once f.order_nodup x
    unfold Matrix.baseEdges
    rw [out_add, rings]
    unfold Matrix.order at hn
    simp only [List.count_append, List.count_reverse] at hn
    unfold front
    have := clauses f.selectors
    omega
  generalize f.baseEdges = es at ha hb bound
  induction es with
  | nil => cases ha
  | cons e es ih =>
    by_cases h : e.1 = x
    · have hn : x ∉ es.map Prod.fst := by
        intro hm
        have := List.count_pos_iff.mpr hm
        simp [out, h] at bound
        omega
      have hx (v : Base) (hv : (x,v) ∈ e :: es) : (x,v) = e :=
        (List.mem_cons.mp hv).resolve_right fun ht => hn (List.mem_map.mpr ⟨_,ht,rfl⟩)
      exact (Prod.mk.inj ((hx _ ha).trans (hx _ hb).symm)).2
    · apply ih
      · exact (List.mem_cons.mp ha).resolve_left fun he => h (congrArg Prod.fst he.symm)
      · exact (List.mem_cons.mp hb).resolve_left fun he => h (congrArg Prod.fst he.symm)
      · simpa [out, List.count_cons, h] using bound

end Lax512824Proofs.GeoRoles.WinnerReview
