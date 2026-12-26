import Lax512824Proofs.GeoRoles.ChordShapes

/-!
Ranks increase through the forward blocks and the clause blocks. They
decrease along the original list of false branches, since this whole
list is reversed. Thus variable chords are nested, with every clause
chord inside them. Distinct clause blocks are disjoint.
-/
namespace Lax512824Proofs.GeoRoles.DrawingReview

private def pos (f : Matrix) (v : Nat) : List Base :=
  [.fork v] ++ f.branch v true ++ [.merge v] ++ bridgeList v

private def neg (f : Matrix) (v : Nat) : List Base := f.branch v false

private def earlier (f : Matrix) (x y : Base) : Prop :=
  f.order.idxOf x < f.order.idxOf y

private theorem rank_order (f : Matrix) :
    f.order.Pairwise (earlier f) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa only [earlier, f.order_nodup.idxOf_getElem] using hij

private theorem across {n : Nat} {g : Nat → List Base} {R : Base → Base → Prop}
    (h : ((List.range n).flatMap g).Pairwise R) {i j : Nat}
    (hi : i ∈ List.range n) (hj : j ∈ List.range n) (hij : i < j) :
    ∀ x ∈ g i, ∀ y ∈ g j, R x y := by
  have h' := (List.pairwise_flatMap.mp h).2
  have ha : i < (List.range n).length := by simpa using hi
  have hb : j < (List.range n).length := by simpa using hj
  simpa only [List.getElem_range] using List.pairwise_iff_getElem.mp h' i j ha hb hij

private theorem forward_order (f : Matrix) :
    (f.variables.flatMap (pos f)).Pairwise (earlier f) :=
  (List.pairwise_append.mp (List.pairwise_append.mp (rank_order f)).1).1

private theorem clause_order (f : Matrix) :
    (f.selectors.flatMap f.block).Pairwise (earlier f) :=
  (List.pairwise_append.mp (List.pairwise_append.mp (rank_order f)).1).2.1

private theorem backward_order (f : Matrix) :
    (f.variables.flatMap (neg f)).Pairwise (fun x y => earlier f y x) :=
  List.pairwise_reverse.mp (List.pairwise_append.mp (rank_order f)).2.1

private theorem before_negative (f : Matrix) {y : Base}
    (hy : y ∈ f.variables.flatMap (neg f)) {x : Base}
    (hx : x ∈ f.variables.flatMap (pos f) ++ f.selectors.flatMap f.block) :
    earlier f x y :=
  (List.pairwise_append.mp (rank_order f)).2.2 x hx y (List.mem_reverse.mpr hy)

private theorem fork_lt_merge (f : Matrix) {v : Nat} (hv : v ∈ f.variables) :
    earlier f (.fork v) (.merge v) := by
  have h := (List.pairwise_flatMap.mp (forward_order f)).1 v hv
  simp only [pos, List.cons_append, List.nil_append] at h
  exact (List.pairwise_cons.mp h).1 _ (by simp)

/-- Every variable chord has one endpoint on each side of the selectors.
For the chord from the fork, its high endpoint is the last in rank
among all the vertices of that variable's false branch. -/
private def variableChord (f : Matrix) (e : Base × Base) : Prop :=
  ∃ v ∈ f.variables, ∃ x ∈ pos f v, ∃ y ∈ neg f v,
    low f.order e = f.order.idxOf x ∧ high f.order e = f.order.idxOf y ∧
    ((x = .fork v ∧ ∀ b ∈ neg f v, f.order.idxOf b ≤ f.order.idxOf y) ∨ x = .merge v)

private def clauseChord (f : Matrix) (e : Base × Base) : Prop :=
  ∃ j ∈ f.selectors, Base.skipClause j ∈ f.block j ∧
    low f.order e = f.order.idxOf (.clause j) ∧
    high f.order e = f.order.idxOf (.skipClause j)

private theorem classify_long {f : Matrix} {e : Base × Base} (h : longForm f e) :
    variableChord f e ∨ clauseChord f e := by
  rcases h with ⟨v,hv,a,xs,hb,rfl⟩ | ⟨v,hv,xs,a,hb,rfl⟩ | ⟨j,hj,rfl⟩
  · have hx : Base.fork v ∈ pos f v := by simp [pos]
    have hy : a ∈ neg f v := by simp [neg,hb]
    have lt := before_negative f (List.mem_flatMap.mpr ⟨v,hv,hy⟩)
      (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨v,hv,hx⟩)))
    refine .inl ⟨v,hv,_,hx,_,hy,Nat.min_eq_left (Nat.le_of_lt lt),
      Nat.max_eq_right (Nat.le_of_lt lt),.inl ⟨rfl,?_⟩⟩
    have hn := (List.pairwise_flatMap.mp (backward_order f)).1 v hv
    change neg f v = _ at hb
    rw [hb] at hn ⊢
    intro b hb'
    rcases List.mem_cons.mp hb' with rfl | h'
    · exact Nat.le_refl _
    exact Nat.le_of_lt ((List.pairwise_cons.mp hn).1 _ h')
  · have hx : Base.merge v ∈ pos f v := by simp [pos]
    have hy : a ∈ neg f v := by simp [neg,hb]
    have lt := before_negative f (List.mem_flatMap.mpr ⟨v,hv,hy⟩)
      (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨v,hv,hx⟩)))
    exact .inl ⟨v,hv,_,hx,_,hy,Nat.min_eq_right (Nat.le_of_lt lt),
      Nat.max_eq_left (Nat.le_of_lt lt),.inr rfl⟩
  · have hs : j ∈ f.selectors := List.mem_range.mpr (by omega)
    have hy : Base.skipClause j ∈ f.block j := by simp [Matrix.block,hj]
    have hc := (List.pairwise_flatMap.mp (clause_order f)).1 j hs
    simp only [Matrix.block, List.cons_append, List.nil_append] at hc
    have lt : earlier f (.clause j) (.skipClause j) :=
      (List.pairwise_cons.mp hc).1 _ (by simp [hj])
    exact .inr ⟨j,hs,hy,Nat.min_eq_left (Nat.le_of_lt lt),Nat.max_eq_right (Nat.le_of_lt lt)⟩

private theorem nested {f : Matrix} {e t : Base × Base}
    (he : variableChord f e) (ht : variableChord f t)
    (hlt : low f.order e < low f.order t) : high f.order t ≤ high f.order e := by
  obtain ⟨i,hi,x,hx,y,hy,lo,up,h⟩ := he
  obtain ⟨j,hj,a,ha,b,hb,lo',up',k⟩ := ht
  rw [lo,lo'] at hlt
  rw [up,up']
  by_cases hij : i < j
  · exact Nat.le_of_lt (across (backward_order f) hi hj hij y hy b hb)
  by_cases hji : j < i
  · exact (Nat.lt_asymm hlt (across (forward_order f) hj hi hji a ha x hx)).elim
  have eq : i = j := by omega
  subst j
  rcases h with ⟨_,bound⟩ | rfl
  · exact bound b hb
  rcases k with ⟨rfl,_⟩ | rfl
  · exact (Nat.lt_asymm hlt (fork_lt_merge f hi)).elim
  exact (Nat.lt_irrefl _ hlt).elim

private theorem inside {f : Matrix} {e t : Base × Base}
    (he : variableChord f e) (ht : clauseChord f t) :
    low f.order e < low f.order t ∧ high f.order t < high f.order e := by
  obtain ⟨i,hi,x,hx,y,hy,lo,up,_⟩ := he
  obtain ⟨j,hj,hskip,lo',up'⟩ := ht
  rw [lo,lo',up,up']
  have hcl : Base.clause j ∈ f.block j := by simp [Matrix.block]
  exact ⟨(List.pairwise_append.mp (List.pairwise_append.mp (rank_order f)).1).2.2 _
      (List.mem_flatMap.mpr ⟨i,hi,hx⟩) _ (List.mem_flatMap.mpr ⟨j,hj,hcl⟩),
    before_negative f (List.mem_flatMap.mpr ⟨i,hi,hy⟩)
      (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨j,hj,hskip⟩)))⟩

private theorem apart {f : Matrix} {e t : Base × Base}
    (he : clauseChord f e) (ht : clauseChord f t)
    (hlt : low f.order e < low f.order t) : high f.order e < low f.order t := by
  obtain ⟨i,hi,hskip,lo,up⟩ := he
  obtain ⟨j,hj,_,lo',_⟩ := ht
  rw [lo,lo'] at hlt
  rw [up,lo']
  have hcl : Base.clause j ∈ f.block j := by simp [Matrix.block]
  by_cases hij : i < j
  · exact across (clause_order f) hi hj hij _ hskip _ hcl
  by_cases hji : j < i
  · exact (Nat.lt_asymm hlt (across (clause_order f) hj hi hji _ hcl _
      (by simp [Matrix.block]))).elim
  have eq : i = j := by omega
  subst j
  exact (Nat.lt_irrefl _ hlt).elim

theorem d2 : ∀ f : Matrix, ∀ e ∈ f.baseEdges, ∀ t ∈ f.baseEdges,
  ¬ (low f.order e < low f.order t ∧ low f.order t < high f.order e ∧
     high f.order e < high f.order t) := by
  rintro f e he t ht ⟨h₁,h₂,h₃⟩
  rcases d1 f e he with hs | hs
  · omega
  rcases d1 f t ht with hk | hk
  · omega
  rcases classify_long hs with hv | hc <;> rcases classify_long hk with hu | hd
  · exact Nat.not_lt_of_ge (nested hv hu h₁) h₃
  · exact Nat.lt_asymm h₃ (inside hv hd).2
  · exact Nat.lt_asymm h₁ (inside hu hc).1
  · exact Nat.lt_asymm h₂ (apart hc hd h₁)

end Lax512824Proofs.GeoRoles.DrawingReview
