import Lax512824Proofs.GeoRoles.WinBaseRow
import Lax512824Proofs.GeoRoles.WinReturn

/-! The player selecting a literal may pass to the next pick in two moves.
A successful literal is exactly one with a marked target. Clause selectors
belong to the other player, who seeks a row with no successful literal. -/
namespace Lax512824Proofs.GeoRoles.WinnerReview
open Lax512824Proofs.GeoRoles.DrawingReview

/-- A winning move, with the existence of its arc checked separately. -/
private def good (f : Matrix) (s : List Role) (t : Role) : Prop :=
  t ∉ s ∧ ¬ wins f.diagram t (t :: s)

private def useHead (f : Matrix) (s : List Role) (xs : List Base) : Prop :=
  ∃ b bs, xs = b :: bs ∧ good f s (br b)

private theorem useHead_cons {f : Matrix} {s : List Role} {b : Base} {bs : List Base} :
    useHead f s (b :: bs) ↔ good f s (br b) := by simp [useHead]

private theorem two_moves {f : Matrix} {s t : List Role} {x y : Role}
    (hx : x ∉ s) (hy : y ∉ x :: s) (harc : ∀ z, (x,z) ∈ f.diagram.arcs ↔ z = y)
    (hm : ∀ r, r ∈ y :: x :: s ↔ r ∈ t) : good f s x ↔ wins f.diagram y t := by
  have hforce : ∀ z, legal f.diagram x (x :: s) z ↔ z = y := by
    intro z
    rw [legal, harc]
    exact ⟨fun h => h.1, fun e => ⟨e, e.symm ▸ hy⟩⟩
  rw [good, forced_step _ (closed f) _ _ _ hforce, Classical.not_not,
    wins_marks f.diagram y _ _ hm, and_iff_right hx]

private theorem outgoing (f : Matrix) (x : Role) (s : List Role) :
    wins f.diagram x s ↔ ∃ t, (x,t) ∈ f.diagram.arcs ∧ good f s t := by
  rw [wins_iff]
  simp only [legal, good, and_assoc]

private theorem pick_move {f : Matrix} {o : Occ} {p s : List Base} (a : Nat → Bool)
    (ho : o ∈ f.occurrences) (he : f.choices o.row = p ++ .pick o :: s) :
    wins f.diagram (br (.pick o)) (seenAtPick f a o) ↔
    truth a o ∨ useHead f (seenAtPick f a o) s := by
  obtain ⟨v, hv, hm, hw⟩ := lemma4 f a o ho
  have hg : good f (seenAtPick f a o) (.mid (.base (.pick o)) v) ↔ truth a o := by
    rw [good, hw, Classical.not_not, and_iff_right hm.2]
  rw [outgoing]
  constructor
  · rintro ⟨t, ht, hgood⟩
    rcases (pick_arc f hv he t).mp ht with rfl | ⟨b,bs,h,rfl⟩
    · exact Or.inl (hg.mp hgood)
    · exact Or.inr ⟨b,bs,h,hgood⟩
  · rintro (h | ⟨b,bs,h,hgood⟩)
    · exact ⟨_, (pick_arc f hv he _).mpr (Or.inl rfl), hg.mpr h⟩
    · exact ⟨_, (pick_arc f hv he _).mpr (Or.inr ⟨b,bs,h,rfl⟩), hgood⟩

private theorem next_pick {f : Matrix} {o t : Occ} {j : Nat} {p s : List Base}
    (a : Nat → Bool) (hj : j < f.count) (ho : o.row = j) (ht : t.row = j)
    (he : f.choices j = p ++ .pick o :: .skipLiteral t :: .pick t :: s) :
    good f (seenAtPick f a o) (br (.skipLiteral t)) ↔
    wins f.diagram (br (.pick t)) (seenAtPick f a t) := by
  have he' : f.choices j = (p ++ [Base.pick o]) ++ .skipLiteral t :: .pick t :: s := by
    simp [he]
  have hn := literal_nodup f hj
  rw [he'] at hn
  have fresh (b : Base) (hb : b ∈ Base.skipLiteral t :: .pick t :: s) :
      br b ∉ seenAtPick f a o := by
    have hp : b ∉ p ++ [Base.pick o] :=
      fun h => (List.nodup_append.mp hn).2.2 b h b hb rfl
    have hf := literal_fresh f a j (b := b) (by rw [he']; exact List.mem_append_right _ hb)
    rw [through_pick a hj ho he]
    intro h
    rcases List.mem_append.mp h with h | h
    · exact hf h
    · obtain ⟨_, h, eq⟩ := List.mem_map.mp h
      cases eq
      exact hp h
  have hstep : (Base.skipLiteral t, Base.pick t) ∈ f.baseEdges := by
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨j, by simp [Matrix.selectors]; omega, ?_⟩
    apply List.mem_append_left
    rw [he']
    exact row_step (p := Base.clause j :: (p ++ [Base.pick o]))
  apply two_moves (fresh _ (by simp))
  · simp [br, fresh (.pick t) (by simp)]
  · exact base_arc_unique f (by simp) (by simp) (by simp) hstep
  · have ht' : f.choices j = (p ++ [Base.pick o, .skipLiteral t]) ++ .pick t :: s := by
      simp [he]
    rw [through_pick a hj ho he, through_pick a hj ht ht']
    intro r
    simp [or_assoc, or_left_comm, or_comm]

private def literalPairs (xs : List Occ) : List Base :=
  xs.flatMap fun t => [.skipLiteral t, .pick t]

private theorem choice_split {f : Matrix} {j : Nat} (hj : j < f.count)
    {p s : List Occ} {o : Occ} (he : f.row j = p ++ o :: s) :
    ∃ q, f.choices j = q ++ Base.pick o :: literalPairs s := by
  have hc : f.count ≠ 0 := by omega
  cases p with
  | nil => exact ⟨[], by simp [Matrix.choices, hc, he, separated, literalPairs]⟩
  | cons t p =>
    refine ⟨.pick t :: (literalPairs p ++ [.skipLiteral o]), ?_⟩
    simp [Matrix.choices, hc, he, separated, literalPairs]

private theorem literal_tail {f : Matrix} (a : Nat → Bool) {j : Nat}
    (hj : j < f.count) {p s : List Occ} {o : Occ} (he : f.row j = p ++ o :: s) :
    wins f.diagram (br (.pick o)) (seenAtPick f a o) ↔ ∃ t ∈ o :: s, truth a t := by
  induction s generalizing p o with
  | nil =>
    obtain ⟨q,hq⟩ := choice_split hj he
    have ho : o ∈ f.row j := by simp [he]
    have hr := occurrence_row_eq ho
    rw [← hr] at hq
    rw [pick_move a (row_sub hj ho) hq]
    simp [useHead, literalPairs]
  | cons t s ih =>
    obtain ⟨q,hq⟩ := choice_split hj he
    have ho : o ∈ f.row j := by simp [he]
    have ht : t ∈ f.row j := by simp [he]
    have hr := occurrence_row_eq ho
    have he' : f.row j = (p ++ [o]) ++ t :: s := by simp [he]
    have hn := next_pick a hj hr (occurrence_row_eq ht)
      (p := q) (s := literalPairs s) hq
    rw [← hr] at hq
    rw [pick_move a (row_sub hj ho) hq]
    change truth a o ∨ useHead _ _ (.skipLiteral t :: .pick t :: literalPairs s) ↔ _
    rw [useHead_cons, hn, ih he']
    constructor
    · rintro (h | ⟨u, hu, h⟩)
      · exact ⟨o, by simp, h⟩
      · exact ⟨u, List.mem_cons_of_mem _ hu, h⟩
    · rintro ⟨u, hu, h⟩
      rcases List.mem_cons.mp hu with rfl | h'
      · exact Or.inl h
      · exact Or.inr ⟨_,h',h⟩

/-- M0. The current pick and later picks are exactly the columns at least this large. -/
theorem m0 : ∀ (f : Matrix) (a : Nat → Bool), ∀ o ∈ f.occurrences,
  (wins f.diagram (br (.pick o)) (seenAtPick f a o) ↔
    ∃ t ∈ f.row o.row, o.col ≤ t.col ∧ truth a t) := by
  intro f a o h
  obtain ⟨j, hj, ho⟩ := List.mem_flatMap.mp h
  obtain ⟨p,s,he⟩ := List.append_of_mem ho
  have hs := increasing_row f j
  rw [he] at hs
  obtain ⟨_,hs,hp⟩ := List.pairwise_append.mp hs
  rw [literal_tail a (List.mem_range.mp hj) he,
    occurrence_row_eq ho, he]
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t, List.mem_append_right p ht, ?_, h⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp hs).1 _ ht)
  · rintro ⟨t,ht,hle,h⟩
    rcases List.mem_append.mp ht with ht | ht
    · have hlt := hp t ht o (by simp)
      exact (Nat.not_lt_of_le hle hlt).elim
    · exact ⟨t, ht, h⟩

private theorem selector_move {f : Matrix} {j : Nat} (a : Nat → Bool)
    (hj : j < max 1 f.count) : wins f.diagram (br (.clause j)) (seenAtClause f a j) ↔
    useHead f (seenAtClause f a j) (f.choices j) ∨
    (j+1 < f.count ∧ good f (seenAtClause f a j) (br (.skipClause j))) := by
  rw [outgoing]
  constructor
  · rintro ⟨t, ht, hgood⟩
    rcases (clause_arc f hj t).mp ht with ⟨b,bs,h,rfl⟩ | ⟨h,rfl⟩
    · exact Or.inl ⟨b,bs,h,hgood⟩
    · exact Or.inr ⟨h,hgood⟩
  · rintro (⟨b,bs,h,hgood⟩ | ⟨h,hgood⟩)
    · exact ⟨_, (clause_arc f hj _).mpr (Or.inl ⟨b,bs,h,rfl⟩), hgood⟩
    · exact ⟨_, (clause_arc f hj _).mpr (Or.inr ⟨h,rfl⟩), hgood⟩

private theorem next_clause {f : Matrix} {j : Nat} (a : Nat → Bool) (hj : j+1 < f.count) :
    good f (seenAtClause f a j) (br (.skipClause j)) ↔
    wins f.diagram (br (.clause (j+1))) (seenAtClause f a (j+1)) := by
  obtain ⟨hx,hy⟩ := selector_fresh f a j
  have hstep : (Base.skipClause j, Base.clause (j+1)) ∈ f.baseEdges := by
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨j, by simp [Matrix.selectors]; omega, ?_⟩
    apply List.mem_append_right
    rw [if_pos hj]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  apply two_moves hx _ _ (skip_clause_marks f a j)
  · simp [br, hy]
  · exact base_arc_unique f (by simp) (by simp) (by simp) hstep

private theorem this_clause {f : Matrix} {j : Nat} (a : Nat → Bool)
    (hj : j < max 1 f.count) : useHead f (seenAtClause f a j) (f.choices j) ↔
    j < f.count ∧ ∀ o ∈ f.row j, ¬ truth a o := by
  by_cases hc : f.count = 0
  · simp [Matrix.choices, hc, useHead]
  have hj' : j < f.count := by omega
  rw [and_iff_right hj']
  cases he : f.row j with
  | nil =>
    have he' : f.choices j = [.empty j] := by simp [Matrix.choices, he, hc]
    have hf := literal_fresh f a j (b := .empty j) (by simp [he'])
    have hw : ¬ wins f.diagram (br (.empty j)) (br (.empty j) :: seenAtClause f a j) := by
      rw [outgoing]
      rintro ⟨t, h, _⟩
      exact empty_arc f j t h
    simp [he', useHead_cons, good, hf, hw]
  | cons o os =>
    have ho : o ∈ f.row j := by simp [he]
    have hr := occurrence_row_eq ho
    have he' : f.choices j = Base.pick o :: literalPairs os := by
      simp [Matrix.choices, he, hc, separated, literalPairs]
    have hf := literal_fresh f a j (b := .pick o) (by simp [he'])
    have hp := through_pick a hj' hr (p := []) he'
    have hm := wins_marks f.diagram (br (.pick o))
      (br (.pick o) :: seenAtClause f a j) (seenAtPick f a o)
      (by intro r; simp [hp, or_comm])
    have hw := m0 f a o (row_sub hj' ho)
    rw [hr, he] at hw
    rw [he', useHead_cons, good, and_iff_right hf, hm, hw]
    have hs := increasing_row f j
    rw [he] at hs
    constructor
    · intro hn t ht h
      refine hn ⟨t, ht, ?_, h⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp hs).1 _ ht)
    · rintro hn ⟨t, ht, _, h⟩
      exact hn t ht h

/-- M1. The selector player can win by reaching any row whose literals are all false. -/
theorem m1 : ∀ (f : Matrix) (a : Nat → Bool) (j : Nat), j < max 1 f.count →
  (wins f.diagram (br (.clause j)) (seenAtClause f a j) ↔
    ∃ i, j ≤ i ∧ i < f.count ∧ ∀ o ∈ f.row i, ¬ truth a o) := by
  intro f a j hj
  induction h : f.count - j using Nat.strongRecOn generalizing j with
  | ind k ih =>
    rw [selector_move a hj, this_clause a hj]
    have advance (hn : j+1 < f.count) :
        good f (seenAtClause f a j) (br (.skipClause j)) ↔
          ∃ i, j+1 ≤ i ∧ i < f.count ∧ ∀ o ∈ f.row i, ¬ truth a o := by
      rw [next_clause a hn]
      exact ih (f.count - (j+1)) (by omega) (j+1) (by omega) rfl
    constructor
    · rintro (hrow | ⟨hn, hgood⟩)
      · exact ⟨j, Nat.le_refl _, hrow⟩
      · obtain ⟨i, hi, hf⟩ := (advance hn).mp hgood
        exact ⟨i, by omega, hf⟩
    · rintro ⟨i,hle,hi,hrow⟩
      by_cases hij : i = j
      · subst i
        exact Or.inl ⟨hi,hrow⟩
      · have hn : j+1 < f.count := by omega
        exact Or.inr ⟨hn,(advance hn).mpr ⟨i, by omega, hi, hrow⟩⟩

end Lax512824Proofs.GeoRoles.WinnerReview
