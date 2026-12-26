import PAK.Key

/-! When no arc is selected, the least sink gets two fresh descriptors. -/
namespace PAK.Keys
open Lax366914.Geography PAK.LocalPlan PAK.Subdivision
open scoped Classical

variable {D : Input}

theorem no_double (ns : ¬ splitting D) (j : Fin D.n) : indegree D j ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi k hk
  have a := (Finset.mem_filter.mp hi).2
  have b := (Finset.mem_filter.mp hk).2
  exact le_antisymm
    (le_of_not_gt fun h => ns ⟨j,k,b,i,h,a⟩)
    (le_of_not_gt fun h => ns ⟨j,i,a,k,h,b⟩)

private theorem no_exit_iff (v : Fin D.n) :
    outdegree D v = 0 ↔ ¬ ∃ i, D.arc v i := by
  constructor
  · rintro h ⟨i,hi⟩
    exact Sink.no_exits D v h i hi
  · intro h
    apply Finset.card_eq_zero.mpr
    ext i
    simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
    exact fun hi => h ⟨i,hi.2⟩

theorem least_sink (hs : ∃ v, outdegree D v = 0) :
    ∃ v, outdegree D v = 0 ∧ sinkAt D v := by
  let t := Finset.univ.filter fun x => outdegree D x = 0
  obtain ⟨x,hx⟩ := hs
  have hn : t.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  let v := t.min' hn
  have hv := (Finset.mem_filter.mp (t.min'_mem hn)).2
  refine ⟨v,hv,(no_exit_iff v).mp hv,?_⟩
  intro k hk
  by_contra h
  exact (not_le_of_gt hk) (t.min'_le k (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(no_exit_iff k).mpr h⟩))

private theorem unique_sink {x y : Fin D.n} (hx : sinkAt D x) (hy : sinkAt D y) : x = y :=
  le_antisymm (le_of_not_gt fun h => hy.1 (hx.2 y h))
    (le_of_not_gt fun h => hx.1 (hy.2 x h))

private def lookupSink {n : ℕ} (x : Key n) : Fin (n+2) :=
  if x.2 = 0 then old x.1 else if x.2 = 1 then a n else b n

attribute [local simp] Sink.inj_old Sink.old_a Sink.old_b Sink.a_old Sink.b_old Sink.ab Sink.ba

theorem layout_sink (D : Input) (ns : ¬ splitting D) (v : Fin D.n)
    (hv : sinkAt D v) : Nonempty (Layout D (Sink.extend D v)) := by
  have shape (x : Key D.n) (hx : present D x) :
      (∃ i, x = (i,0)) ∨ x = (v,1) ∨ x = (v,2) := by
    rcases x with ⟨i,k⟩
    rcases hx with h | d | ⟨_,s⟩
    · exact .inl ⟨i,Prod.ext rfl h⟩
    · exact (ns ⟨i,d⟩).elim
    · have h : i = v := unique_sink s hv
      subst i
      rcases show k = 0 ∨ k = 1 ∨ k = 2 from by omega with rfl|rfl|rfl
      · exact .inl ⟨_,rfl⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
  refine ⟨⟨lookupSink,rfl,?_,?_,?_⟩⟩
  · intro x y hx hy
    rcases shape x hx with ⟨i,rfl⟩|rfl|rfl <;>
      rcases shape y hy with ⟨j,rfl⟩|rfl|rfl <;> simp [lookupSink]
  · intro j
    have tr : j = b D.n ∨ j = a D.n ∨ ∃ i, j = old i := by
      refine Fin.cases (.inl rfl) (fun k => .inr ?_) j
      exact Fin.cases (.inl rfl) (fun w => .inr ⟨w,rfl⟩) k
    rcases tr with rfl|rfl|⟨i,rfl⟩
    · exact ⟨(v,2),.inr (.inr ⟨ns,hv⟩),rfl⟩
    · exact ⟨(v,1),.inr (.inr ⟨ns,hv⟩),rfl⟩
    · exact ⟨(i,0),.inl rfl,rfl⟩
  · intro x y hx hy
    have noPick (i j : Fin D.n) : ¬ Pick D i j := fun p => ns ⟨j,i,p⟩
    rcases shape x hx with ⟨i,rfl⟩|rfl|rfl <;>
      rcases shape y hy with ⟨j,rfl⟩|rfl|rfl <;> simp [step,lookupSink,ns,noPick]

end PAK.Keys
