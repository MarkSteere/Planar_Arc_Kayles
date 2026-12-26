import PAK.Rules

/-!
# Excluding the old value

Planar Bipartite Arc Kayles, version 2.1.1, pages 7 and 8. For each
legal move the local rules yield either a regular endpoint with changed
formula or a reply whose three changes cancel. All comparisons in this
file concern the proposed formula F. The ordinary value used for an
internal move belongs to the forest alone.
-/

namespace PAK.Board
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

variable {D : Lax366914.Geography.Input} {V : Type} [DecidableEq V]
  {L : Board D V} {R : Finset V → Prop} {S : Finset V}

private theorem different {T : Finset V}
    (hd : (L.forest S ^^^ L.forest T) ^^^ ((L.H S ^^^ L.H T) ^^^ (L.g S ^^^ L.g T)) ≠ 0) :
    L.F T ≠ L.F S := by
  intro he
  apply hd
  rw [← L.delta S T, he, Nat.xor_self]

/- Losing an exit introduces a charge exactly when its entrance is present. -/
omit [DecidableEq V] in
private theorem lose_exit (L : Board D V) (A B : Finset (Fin D.n)) {i : Fin D.n}
    (hi : i ∈ B) :
    L.charge (A \ B.erase i) = L.charge (A \ B) ^^^ (if i ∈ A then L.label i else 0) := by
  by_cases ha : i ∈ A
  · have he : A \ B.erase i = insert i (A \ B) := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      grind
    rw [if_pos ha, he, L.charge_insert (by simp [hi]), Nat.xor_comm]
  · have he : A \ B.erase i = A \ B := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      grind
    rw [if_neg ha, he, Nat.xor_zero]

private theorem token_ne {i j : Fin D.n}
    (h : (i,j) ∈ Posts.choices D (L.A S) (L.B S)) :
    L.F (remove S (L.b i) (L.a j)) ≠ L.F S := by
  obtain ⟨ha, hb, hp⟩ := L.external S i j
  have hH : L.H (remove S (L.b i) (L.a j)) = L.H S := (L.token h).2
  have hf : L.forest (remove S (L.b i) (L.a j)) = L.forest S := congrArg (value L.graph) hp
  apply different
  rw [hf, hH, Nat.xor_self, Nat.xor_self, Nat.zero_xor, Nat.zero_xor]
  apply Offsets.entrance_change
  rw [g, ha, hb]
  exact Posts.g_ne D h

private theorem external_ne (r : L.Rules R) (hs : R S)
    {i j : Fin D.n} (hi : i ∈ L.B S) (hj : j ∈ L.A S) (hn : j ∉ L.B S)
    (ha : D.arc i j) (ht : L.After R (remove S (L.b i) (L.a j))) :
    L.F (remove S (L.b i) (L.a j)) ≠ L.F S := by
  obtain ⟨hA, hB, hP⟩ := L.external S i j
  have hf : L.forest (remove S (L.b i) (L.a j)) = L.forest S := congrArg (value L.graph) hP
  have cut : (L.A S).erase j \ L.B S = (L.A S \ L.B S).erase j := by
    ext k
    simp [and_assoc]
  let k := if i ∈ (L.A S).erase j then L.label i else 0
  have hk : k = 0 ∨ k = 12 ^^^ L.label j := by
    unfold k
    split
    · right
      have ne := L.opposite i j ha
      rcases L.labels i with h | h <;> rcases L.labels j with t | t <;>
        rw [h, t] at ne ⊢ <;> first | rfl | exact (ne rfl).elim
    · exact .inl rfl
  have hH : L.H S ^^^ L.H (remove S (L.b i) (L.a j)) = L.label j ^^^ k := by
    unfold H
    rw [hA, hB, lose_exit L _ _ hi, cut, L.charge_erase (Finset.mem_sdiff.mpr ⟨hj, hn⟩),
      Nat.xor_assoc (L.charge _) (L.label j), Nat.xor_xor_cancel_left]
  apply different
  rw [hf, Nat.xor_self, Nat.zero_xor, hH]
  exact Offsets.into_entrance (L.labels j) hk (low_change r hs ht)

private theorem exit_ne (r : L.Rules R) (hs : R S) {i : Fin D.n} {x : V}
    (hi : i ∈ L.B S) (hx : x ∈ L.P S) (hadj : L.graph.Adj (L.b i) x) :
    L.After R (remove S (L.b i) x) ∧ L.F (remove S (L.b i) x) ≠ L.F S := by
  obtain ⟨ht, hd⟩ := r.exit hs hi hx hadj
  obtain ⟨ab, b⟩ := Exits.exit_change (L.labels i) hd
  obtain ⟨ha, hb, hp⟩ := L.exit_spoke S i (L.mem_P.mp hx).2
  have hf := congrArg (value L.graph) hp
  change L.forest (remove S (L.b i) x) = value L.graph ((L.P S).erase x) at hf
  have hH : L.H S ^^^ L.H (remove S (L.b i) x) =
      if i ∈ L.A S then L.label i else 0 := by
    unfold H
    rw [ha, hb, lose_exit L _ _ hi, Nat.xor_xor_cancel_left]
  refine ⟨ht, different ?_⟩
  rw [hf, hH]
  by_cases ha' : i ∈ L.A S
  · rw [if_pos ha', ← Nat.xor_assoc]
    exact ab _ (low_change r hs ht)
  · have hz : L.g (remove S (L.b i) x) = 0 := by
      rw [g, ha, hb]
      apply Posts.g_zero
      intro j hj
      obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
      by_contra hn
      exact hne (r.unique hs j hj' hn i hi ha')
    rw [if_neg ha', Nat.zero_xor, hz, Nat.xor_zero]
    exact b _ (Posts.bound D (r.unique hs) r.degree)

private theorem entry_ne (r : L.Rules R) (hs : R S) {i : Fin D.n} {x : V}
    (hi : i ∈ L.A S) (hn : i ∉ L.B S) (hx : x ∈ L.P S) (hadj : L.graph.Adj (L.a i) x) :
    L.After R (remove S (L.a i) x) ∧ L.F (remove S (L.a i) x) ≠ L.F S := by
  obtain ⟨ht, hd⟩ := r.entry hs hi hn hx hadj
  have ho := (L.mem_P.mp hx).2
  have hf := congrArg (value L.graph) (L.entrance S i ho).2.2
  change L.forest (remove S (L.a i) x) = value L.graph ((L.P S).erase x) at hf
  obtain ⟨hg, hH⟩ := L.lone hi hn ho
  refine ⟨ht, different ?_⟩
  rw [hf, hg, hH, Nat.xor_xor_cancel_left, Nat.xor_self, Nat.xor_zero, Nat.xor_comm]
  exact Offsets.entrance_change hd

private theorem internal_ne {e : V × V} (he : e ∈ moves L.graph (L.P S)) :
    L.F (remove S e.1 e.2) ≠ L.F S := by
  obtain ⟨hx, hy, _⟩ := (mem_moves _).mp he
  obtain ⟨ha, hb, hp⟩ := L.internal S (L.mem_P.mp hx).2 (L.mem_P.mp hy).2
  have hg : L.g (remove S e.1 e.2) = L.g S := by rw [g, ha, hb]; rfl
  have hH : L.H (remove S e.1 e.2) = L.H S := by rw [H, ha, hb]; rfl
  apply different
  rw [hg, hH, Nat.xor_self, Nat.xor_self, Nat.xor_zero, Nat.xor_zero]
  apply Offsets.entrance_change
  rw [forest, hp]
  exact excludes L.graph he

/-- Each move changes the proposed value at a regular endpoint, or admits
a reply restoring the proposed value at a regular endpoint. -/
theorem exclusion (r : L.Rules R) (hs : R S) {e : V × V} (he : e ∈ moves L.graph S) :
    (L.After R (remove S e.1 e.2) ∧ L.F (remove S e.1 e.2) ≠ L.F S) ∨
      L.Reply R S (remove S e.1 e.2) := by
  rcases r.classify hs he with ⟨i, j, hi, hj, ha, hm⟩ |
    ⟨i, x, hi, hx, hadj, hm⟩ | ⟨i, x, hi, hx, hadj, hm⟩ | hf
  · rw [hm]
    by_cases hbj : j ∈ L.B S
    · by_cases hai : i ∈ L.A S
      · exact .inr (r.early hs hi hai hj hbj ha)
      · have hc : (i,j) ∈ Posts.choices D (L.A S) (L.B S) :=
          (Posts.mem_choices D).mpr ⟨hi, hai, hbj, hj, ha⟩
        exact .inl ⟨r.follow hs hc, token_ne hc⟩
    · have ht := r.intoA hs hi hj hbj ha
      exact .inl ⟨ht, external_ne r hs hi hj hbj ha ht⟩
  · rw [hm]
    exact .inl (exit_ne r hs hi hx hadj)
  · rw [hm]
    by_cases hb : i ∈ L.B S
    · exact .inr (r.both hs hi hb hx hadj)
    · exact .inl (entry_ne r hs hi hb hx hadj)
  · by_cases hl : L.forest S ^^^ value L.graph (remove (L.P S) e.1 e.2) < 4
    · exact .inl ⟨r.low hs hf hl, internal_ne hf⟩
    · exact .inr (r.internalHigh hs hf (Nat.le_of_not_gt hl))

end PAK.Board
