import PAK.Rules

/-!
# Replies at surviving posts, pages 7–8

Predict the post sets at the end of two moves before selecting a mark.
The intermediate position may have more than one exit-only site. No rule
about regularity or the restricted value is applied there.
-/

namespace PAK.Board
open Lax366914
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

variable {D : Geography.Input} {V : Type} [DecidableEq V] {L : Board D V}
  {R : Finset V → Prop} {S T : Finset V} {i j : Fin D.n}

/-- Deleting exits cannot add an exit-only site, provided every entrance
removed in the meantime also loses its exit. -/
private theorem still_unique {A B A' B' : Finset (Fin D.n)}
    (hu : Posts.Unique A B) (hb : B' ⊆ B) (ha : ∀ k ∈ B', k ∈ A → k ∈ A') :
    Posts.Unique A' B' := by
  intro u uB uA v vB vA
  exact hu u (hb uB) (fun h => uA (ha u uB h)) v (hb vB) (fun h => vA (ha v vB h))

private theorem predicted_low (hd : ∀ v, Geography.outdegree D v ≤ 2)
    (hu : Posts.Unique (L.A S) (L.B S)) {A B : Finset (Fin D.n)}
    (hv : Posts.Unique A B) : L.g S ^^^ Posts.g D A B < 4 := by
  have a : L.g S ≤ 2 := Posts.bound D hu hd
  have b := Posts.bound D hv hd
  exact Nat.xor_lt_two_pow (n := 2) (by omega) (by omega)

/-- The post sets after consuming bⱼ do not depend on the selected mark. -/
private theorem of_exit_mark {y : V} (hy : y ∈ L.P T)
    (legal : (L.b j, y) ∈ moves L.graph T)
    (ok : L.After R (remove T (L.b j) y))
    (eq : L.forest S ^^^ value L.graph ((L.P T).erase y) =
      (L.g S ^^^ Posts.g D (L.A T) ((L.B T).erase j)) ^^^
      (L.H S ^^^ L.charge (L.A T \ (L.B T).erase j))) : L.Reply R S T := by
  obtain ⟨ua, ub, up⟩ := L.exit_spoke T j (L.mem_P.mp hy).2
  refine ⟨(L.b j, y), legal, ok, ?_⟩
  change L.forest S ^^^ L.forest (remove T (L.b j) y) = _
  simp only [forest, g, H, ua, ub, up] at eq ⊢
  exact eq

/-- The early external move from AB to AB. The target site supplies its
exit table after the attack. The hypothesis on regularity concerns only
the endpoints obtained by consuming this exit with a forest mark. -/
theorem early_reply (hd : ∀ v, Geography.outdegree D v ≤ 2)
    (hu : Posts.Unique (L.A S) (L.B S))
    (ib : i ∈ L.B S) (ia : i ∈ L.A S) (_ja : j ∈ L.A S) (jb : j ∈ L.B S)
    (arc : D.arc i j)
    (table : Exits.Realizes L.graph (L.P (remove S (L.b i) (L.a j))) (L.b j) (L.label j) none)
    (regular : ∀ y ∈ L.P (remove S (L.b i) (L.a j)), L.graph.Adj (L.b j) y →
      L.After R (remove (remove S (L.b i) (L.a j)) (L.b j) y)) :
    L.Reply R S (remove S (L.b i) (L.a j)) := by
  let T := remove S (L.b i) (L.a j)
  have ij : i ≠ j := fun e => L.opposite i j arc (congrArg L.label e)
  have opp : L.label i = 12 ^^^ L.label j := by
    have ne := L.opposite i j arc
    generalize hi : L.label i = a, hj : L.label j = b at ne ⊢
    have va := L.labels i
    have vb := L.labels j
    rw [hi] at va
    rw [hj] at vb
    rcases va with rfl | rfl <;> rcases vb with rfl | rfl <;> first | contradiction | rfl
  obtain ⟨ta, tb, tp⟩ := L.external S i j
  have live : L.b j ∈ T := L.mem_B.mp (tb ▸ Finset.mem_erase.mpr ⟨ij.symm, jb⟩)
  have unique : Posts.Unique (L.A T) ((L.B T).erase j) := by
    unfold T
    rw [ta, tb]
    apply still_unique (D := D) hu
    · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    · exact fun _ hk ha => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, ha⟩
  have charge : L.H S ^^^ L.charge (L.A T \ (L.B T).erase j) = L.label i := by
    have sets : L.A T \ (L.B T).erase j = insert i (L.A S \ L.B S) := by
      unfold T
      rw [ta, tb]
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      grind
    have fresh : i ∉ L.A S \ L.B S := fun h => (Finset.mem_sdiff.mp h).2 ib
    rw [sets, L.charge_insert fresh, H, Nat.xor_left_comm, Nat.xor_self, Nat.xor_zero]
  have high := Offsets.external_reply (L.labels j) opp (predicted_low hd hu unique)
  obtain ⟨y, hy, legal, d⟩ := Exits.high_spoke (L.labels j) high L.sub live table
  apply of_exit_mark hy legal (regular _ hy ((mem_moves _).mp legal).2.2)
  rw [charge, Nat.xor_comm _ (L.label i), forest, ← tp]
  exact d

/-- A high attack can damage a shared row. For each unblocked source keep
a mark that restores regularity, rather than assuming this for all replies. -/
structure SafeExits (L : Board D V) (R : Finset V → Prop) (T : Finset V)
    (i : Fin D.n) (bad : Option Exits.Source) : Prop where
  privateExit : ∀ k, some (.inl k) ≠ bad → ∃ y ∈ L.P T, L.graph.Adj (L.b i) y ∧
    L.After R (remove T (L.b i) y) ∧
    L.forest T ^^^ value L.graph ((L.P T).erase y) = Exits.J (L.label i) k
  sharedExit : ∀ q k d, some (.inr q) ≠ bad → Exits.table (L.label i) q k = some d →
    ∃ y ∈ L.P T, L.graph.Adj (L.b i) y ∧ L.After R (remove T (L.b i) y) ∧
    L.forest T ^^^ value L.graph ((L.P T).erase y) = d

/-- A tree move, or the first move at a private entrance, can be answered
at a live exit when the required offset is high. -/
private theorem of_safe_exits {bad : Option Exits.Source} (ib : i ∈ L.B T)
    (safe : L.SafeExits R T i bad)
    (high : Exits.U (L.label i) ((L.forest S ^^^ L.forest T) ^^^
      ((L.g S ^^^ Posts.g D (L.A T) ((L.B T).erase i)) ^^^
       (L.H S ^^^ L.charge (L.A T \ (L.B T).erase i))))) :
    L.Reply R S T := by
  have pick (d : ℕ) (hd : Exits.U (L.label i) d) :
      ∃ y ∈ L.P T, L.graph.Adj (L.b i) y ∧ L.After R (remove T (L.b i) y) ∧
        L.forest T ^^^ value L.graph ((L.P T).erase y) = d := by
    rcases Exits.avoid (L.labels i) hd bad with ⟨k, ok, rfl⟩ | ⟨q, k, ok, eq⟩
    · exact safe.privateExit k ok
    · exact safe.sharedExit q k d ok eq
  obtain ⟨y, hy, adj, reg, val⟩ := pick _ high
  apply of_exit_mark hy ((mem_moves _).mpr ⟨L.mem_B.mp ib, L.sub hy, adj⟩) reg
  rw [← Nat.xor_xor_cancel_left (L.forest S ^^^ L.forest T)
      ((L.g S ^^^ _) ^^^ (L.H S ^^^ _)), ← val, Nat.xor_assoc,
      ← Nat.xor_assoc (L.forest T), Nat.xor_self, Nat.zero_xor]

/-- A high internal attack at a B or AB site. The tree lemma is needed
here in the form d ∈ U_h, which is stronger than d ≥ 4. -/
theorem internal_exit_reply (hd : ∀ v, Geography.outdegree D v ≤ 2)
    (hu : Posts.Unique (L.A S) (L.B S)) (ib : i ∈ L.B S)
    {e : V × V} (he : e ∈ moves L.graph (L.P S)) {bad : Option Exits.Source}
    (d : Exits.U (L.label i) (L.forest S ^^^ value L.graph (remove (L.P S) e.1 e.2)))
    (safe : L.SafeExits R (remove S e.1 e.2) i bad) :
    L.Reply R S (remove S e.1 e.2) := by
  obtain ⟨hx, hy, _⟩ := (mem_moves _).mp he
  obtain ⟨ta, tb, tp⟩ := L.internal S (L.mem_P.mp hx).2 (L.mem_P.mp hy).2
  apply of_safe_exits (tb ▸ ib) safe
  simp only [ta, tb, forest, tp]
  have unique : Posts.Unique (L.A S) ((L.B S).erase i) :=
    still_unique (D := D) hu (Finset.erase_subset _ _) (fun _ _ h => h)
  have hi := Exits.high_reply (L.labels i) d (predicted_low hd hu unique)
  by_cases ia : i ∈ L.A S
  · have eq : L.A S \ (L.B S).erase i = insert i (L.A S \ L.B S) := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      grind
    have fresh : i ∉ L.A S \ L.B S := fun h => (Finset.mem_sdiff.mp h).2 ib
    rw [eq, L.charge_insert fresh, H, Nat.xor_left_comm (L.charge _), Nat.xor_self,
      Nat.xor_zero, Nat.xor_comm _ (L.label i), ← Nat.xor_assoc]
    exact hi.2
  · have eq : L.A S \ (L.B S).erase i = L.A S \ L.B S := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      grind
    rw [eq, H, Nat.xor_self, Nat.xor_zero]
    exact hi.1

/-- At an entrance-only site an intact tree attack needs only the high
indices. A low index is requested only when the attack offset is outside
U_h, so the attacked tree must have been a remnant. -/
theorem internal_entrance_reply (ia : i ∈ L.A S) (ib : i ∉ L.B S)
    {e : V × V} (he : e ∈ moves L.graph (L.P S))
    (lo : 4 ≤ L.forest S ^^^ value L.graph (remove (L.P S) e.1 e.2))
    (hi : L.forest S ^^^ value L.graph (remove (L.P S) e.1 e.2) < 16)
    (supply : ∀ q : ℕ, q < 16 → q / 4 ≠ L.label i / 4 →
      (q < 4 → ¬ Exits.U (L.label i) (L.forest S ^^^ value L.graph (remove (L.P S) e.1 e.2))) →
      ∃ y ∈ L.P (remove S e.1 e.2), L.graph.Adj (L.a i) y ∧
        L.After R (remove (remove S e.1 e.2) (L.a i) y) ∧
        L.forest (remove S e.1 e.2) ^^^ value L.graph ((L.P (remove S e.1 e.2)).erase y) = q) :
    L.Reply R S (remove S e.1 e.2) := by
  let T := remove S e.1 e.2
  obtain ⟨hx, hy, _⟩ := (mem_moves _).mp he
  obtain ⟨ta, tb, tp⟩ := L.internal S (L.mem_P.mp hx).2 (L.mem_P.mp hy).2
  have ff : value L.graph (remove (L.P S) e.1 e.2) = L.forest T :=
    congrArg (value L.graph) tp.symm
  rw [ff] at lo hi supply
  obtain ⟨lt, ne⟩ := Offsets.index (L.labels i) lo hi
  have need : L.label i ^^^ (L.forest S ^^^ L.forest T) < 4 →
      ¬ Exits.U (L.label i) (L.forest S ^^^ L.forest T) := by
    intro low high
    have ge := (Exits.high_reply (L.labels i) high (l := 0) (by decide)).2.1
    rw [Nat.xor_zero, Nat.xor_comm] at ge
    exact low.not_ge ge
  obtain ⟨y, hy, adj, reg, val⟩ := supply _ lt ne need
  have ha : i ∈ L.A T := ta ▸ ia
  have hb : i ∉ L.B T := tb ▸ ib
  have legal : (L.a i, y) ∈ moves L.graph T :=
    (mem_moves _).mpr ⟨L.mem_A.mp ha, L.sub hy, adj⟩
  have yg := (L.mem_P.mp hy).2
  obtain ⟨g', h'⟩ := L.lone ha hb yg
  have gt : L.g T = L.g S := by unfold T g; rw [ta, tb]
  have ht : L.H T = L.H S := by unfold T H; rw [ta, tb]
  refine ⟨(L.a i, y), legal, reg, ?_⟩
  change L.forest S ^^^ L.forest (remove T (L.a i) y) =
    (L.g S ^^^ L.g (remove T (L.a i) y)) ^^^ (L.H S ^^^ L.H (remove T (L.a i) y))
  rw [g', h', gt, ht, Nat.xor_self, Nat.zero_xor, Nat.xor_xor_cancel_left]
  have fp : L.forest (remove T (L.a i) y) = value L.graph ((L.P T).erase y) :=
    congrArg (value L.graph) (L.entrance T i yg).2.2
  rw [fp, ← Nat.xor_xor_cancel_left (L.forest T) (value _ _), val,
    Nat.xor_left_comm (L.forest T) (L.label i), Nat.xor_left_comm (L.forest S) (L.label i),
    Nat.xor_left_comm (L.forest T) (L.forest S), Nat.xor_self, Nat.xor_zero, Nat.xor_self,
    Nat.xor_zero]

end PAK.Board
