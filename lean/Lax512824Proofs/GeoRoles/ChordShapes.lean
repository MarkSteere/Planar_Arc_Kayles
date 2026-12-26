import Lax512824Proofs.GeoRoles.RankDefs

/-! The only steps missing from consecutive ranks are those entering
and leaving a reversed branch and those that bypass a clause. -/
namespace Lax512824Proofs.GeoRoles.DrawingReview

private def forward (f : Matrix) (v : Nat) : List Base :=
  [.fork v] ++ f.branch v true ++ [.merge v] ++ bridgeList v

private theorem in_flat {n : Nat} {xs : List Nat} (g : Nat → List Base) (h : n ∈ xs) :
    g n <:+: xs.flatMap g := by
  obtain ⟨p,s,rfl⟩ := List.append_of_mem h
  exact ⟨p.flatMap g,s.flatMap g,by simp⟩

private theorem adjacent_blocks (g : Nat → List Base) {n i : Nat} (h : i+1 < n) :
    g i ++ g (i+1) <:+: (List.range n).flatMap g := by
  obtain ⟨k, hk⟩ : ∃ k, n = (i+2)+k := ⟨n-(i+2), by omega⟩
  subst n
  rw [List.range_add, List.range_succ, List.range_succ]
  exact ⟨(List.range i).flatMap g, ((List.range k).map (fun j => i+2+j)).flatMap g, by simp⟩

private theorem forward_block (f : Matrix) {v : Nat} (hv : v ∈ f.variables) :
    forward f v ++ [f.following v] <:+: f.order := by
  change _ <:+: (f.variables.flatMap (forward f) ++ f.selectors.flatMap f.block) ++ _
  apply List.IsInfix.trans _ List.infix_append_left
  unfold Matrix.following
  split
  next h =>
    apply List.IsInfix.trans _ List.infix_append_left
    apply List.IsInfix.trans _ (adjacent_blocks (forward f) h)
    exact ⟨[],f.branch (v+1) true ++ [.merge (v+1)] ++ bridgeList (v+1), by simp [forward]⟩
  next h =>
    have hn : 2*f.rounds = v+1 := by
      have hi : v < 2*f.rounds := List.mem_range.mp hv
      omega
    obtain ⟨k,hk⟩ : ∃ k, max 1 f.count = k+1 := ⟨max 1 f.count - 1, by omega⟩
    unfold Matrix.variables Matrix.selectors
    rw [hn, hk, List.range_succ, List.range_eq_range' (n := k+1), List.range'_succ]
    refine ⟨(List.range v).flatMap (forward f), ?_, ?_⟩
    · exact f.choices 0 ++ (if 1 < f.count then [.skipClause 0] else []) ++
        (List.range' 1 k).flatMap f.block
    · simp [Matrix.block]

private theorem pair_in_step {xs : List Base} {e : Base × Base} (h : e ∈ steps xs) :
    [e.1,e.2] <:+: xs := by
  induction xs with
  | nil => simp [steps] at h
  | cons a xs ih =>
    cases xs with
    | nil => simp [steps] at h
    | cons b xs =>
      change e ∈ (a,b) :: steps (b :: xs) at h
      rcases List.mem_cons.mp h with rfl | he
      · exact ⟨[],xs,rfl⟩
      obtain ⟨p,s,hp⟩ := ih he
      exact ⟨a :: p,s,congrArg (List.cons a) hp⟩

private theorem in_rank {f : Matrix} {p s : List Base} {a : Base}
    (h : p ++ a :: s = f.order) : f.order.idxOf a = p.length := by
  have nd := f.order_nodup
  rw [← h] at nd ⊢
  have ha : a ∉ p := fun hp => (List.nodup_append.mp nd).2.2 a hp a (by simp) rfl
  simp [List.idxOf_append, ha]

private theorem pair_rank {f : Matrix} {a b : Base} (h : [a,b] <:+: f.order) :
    f.order.idxOf a + 1 = f.order.idxOf b := by
  obtain ⟨p,s,hp⟩ := h
  have ha : p ++ a :: b :: s = f.order := by simpa using hp
  have hb : (p ++ [a]) ++ b :: s = f.order := by simpa using hp
  simp [in_rank ha, in_rank hb]

private theorem short_step {f : Matrix} {xs : List Base} {e : Base × Base}
    (h : e ∈ steps xs) (hx : xs <:+: f.order) :
    low f.order e + 1 = high f.order e := by
  have h' := pair_rank ((pair_in_step h).trans hx)
  unfold low high
  omega

private theorem reverse_step {f : Matrix} {xs : List Base} {e : Base × Base}
    (h : e ∈ steps xs) (hx : xs.reverse <:+: f.order) :
    low f.order e + 1 = high f.order e := by
  have h' : [e.2,e.1] <:+: f.order := (pair_in_step h).reverse.trans hx
  have ht := pair_rank h'
  unfold low high
  omega

private theorem until_last (x : Base) (xs : List Base) (z : Base) {e : Base × Base}
    (he : e ∈ steps (x :: xs ++ [z])) :
    e ∈ steps (x :: xs) ∨ ∃ p a, x :: xs = p ++ [a] ∧ e = (a,z) := by
  induction xs generalizing x with
  | nil =>
    right
    exact ⟨[],x,rfl,List.mem_singleton.mp he⟩
  | cons y xs ih =>
    change e ∈ (x,y) :: steps (y :: xs ++ [z]) at he
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl (.head _)
    rcases ih y he with hi | ⟨p,a,hp,h⟩
    · exact Or.inl (.tail _ hi)
    exact Or.inr ⟨x :: p,a,congrArg (List.cons x) hp,h⟩

private theorem negative (f : Matrix) {v : Nat} (hv : v ∈ f.variables)
    {e : Base × Base} (he : e ∈ steps ([Base.fork v] ++ f.branch v false ++ [.merge v])) :
    low f.order e + 1 = high f.order e ∨ longForm f e := by
  have hx : (f.branch v false).reverse <:+: f.order :=
    (in_flat (fun i => f.branch i false) hv).reverse.trans List.infix_append_right
  have hn : f.branch v false ≠ [] := by
    simp only [Matrix.branch]
    cases f.occurrences.filter (fun o => o.col == 2*v + Bool.toNat false) <;>
      simp [separated]
  obtain ⟨a,xs,h⟩ := List.exists_cons_of_ne_nil hn
  rw [h] at he hx
  change e ∈ (.fork v,a) :: steps (a :: xs ++ [.merge v]) at he
  rcases List.mem_cons.mp he with he | he
  · exact .inr (.inl ⟨v,hv,a,xs,h,he⟩)
  rcases until_last _ _ _ he with hi | ⟨p,z,hz,eq⟩
  · exact .inl (reverse_step hi hx)
  exact .inr (.inr (.inl ⟨v,hv,p,z,h.trans hz,eq⟩))

theorem d1 : ∀ f : Matrix, ∀ e ∈ f.baseEdges,
  low f.order e + 1 = high f.order e ∨ longForm f e := by
  intro f e he
  rcases List.mem_append.mp he with hr | hc
  · obtain ⟨v,hv,he⟩ := List.mem_flatMap.mp hr
    have hb := forward_block f hv
    rcases List.mem_append.mp he with sides | bridge
    · rcases List.mem_append.mp sides with pos | neg
      · exact .inl (short_step pos (List.infix_append_left.trans
          (List.infix_append_left.trans hb)))
      exact negative f hv neg
    · left
      apply short_step bridge
      apply List.IsInfix.trans _ hb
      exact ⟨[.fork v] ++ f.branch v true, [], by simp [forward]⟩
  obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp hc
  have hs : f.selectors.flatMap f.block <:+: f.order :=
    List.infix_append_right.trans List.infix_append_left
  rcases List.mem_append.mp he with choices | bypass
  · exact .inl (short_step choices (List.infix_append_left.trans ((in_flat _ hj).trans hs)))
  split at bypass
  next h =>
    rcases List.mem_cons.mp bypass with h' | h'
    · exact .inr (.inr (.inr ⟨j,h,h'⟩))
    have eh : e = (.skipClause j, .clause (j+1)) := List.mem_singleton.mp h'
    subst e
    have hh : j+1 < max 1 f.count := by omega
    have pair : [Base.skipClause j, .clause (j+1)] <:+: f.order := by
      apply List.IsInfix.trans _ ((adjacent_blocks f.block hh).trans hs)
      exact ⟨[.clause j] ++ f.choices j,
        f.choices (j+1) ++ (if j+1+1 < f.count then [.skipClause (j+1)] else []),
        by simp [Matrix.block,h]⟩
    have ht := pair_rank pair
    left
    simp only [low,high]
    omega
  next => simp at bypass

end Lax512824Proofs.GeoRoles.DrawingReview
