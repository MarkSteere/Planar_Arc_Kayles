import PAK.Check

/-!
# Soundness of the packed option set

Bit k stands for an available cut whose remaining pieces have total k.
A failed lookup propagates as 16. The bound on the packed menu rejects
this sentinel for every available move.
-/

namespace PAK.Tree

theorem sum_lt (t : Tab) (s : ℕ) (ps : List ℕ) (h : sum t s ps < 16) :
    ∀ p ∈ ps, t.score (s &&& p) < 16 := by
  induction ps with
  | nil => simp
  | cons m ms ih =>
    rw [sum] at h
    split at h
    · rename_i ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hm
      · exact ok.1
      · exact ih ok.2 p hm
    · exact (Nat.lt_irrefl _ h).elim

/-- A successful lookup recovers its own key, so even collisions in the
indexing function cannot substitute a check on a different position. -/
theorem cell_sound {c : Cert} {s x h : ℕ} (hn : 0 < c.t.n)
    (hall : Cells c x h 0 c.t.n) (hs : c.t.score s < 16) :
    cell c x h s (c.t.score s) (c.t.tag s) = true := by
  have hp : c.t.pos s < c.t.n := Nat.mod_lt _ hn
  have row := hall (c.t.pos s) (Nat.zero_le _) hp
  change cell c x h (c.t.get s >>> 5) (c.t.get s &&& 15) (c.t.tag s) = true at row
  unfold Tab.score at hs ⊢
  dsimp only at hs ⊢
  split at hs
  · rename_i ok
    rw [if_pos ok]
    rwa [beq_iff_eq.mp ok] at row
  · exact (Nat.lt_irrefl _ hs).elim

theorem opt_bit {t : Tab} {s k : ℕ} {c : Cut} :
    (opt t s c).testBit k = true ↔ (s &&& c.mask) = c.mask ∧ sum t s c.ps = k := by
  by_cases hm : (s &&& c.mask) = c.mask
  · simp [opt, hm, Nat.testBit_two_pow]
  · simp [opt, hm]

theorem menu_bit {t : Tab} {s k : ℕ} {cs : List Cut} :
    (menu t s cs).testBit k = true ↔
      ∃ c ∈ cs, (s &&& c.mask) = c.mask ∧ sum t s c.ps = k := by
  induction cs with
  | nil => simp [menu]
  | cons c cs ih =>
    simp only [menu, Nat.testBit_or, Bool.or_eq_true, opt_bit, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨d,hd,h⟩)
      · exact ⟨c, .inl rfl, h⟩
      · exact ⟨d, .inr hd, h⟩
    · rintro ⟨d, rfl | hd, h⟩
      · exact .inl h
      · exact .inr ⟨d, hd, h⟩

theorem mex_spec {t : Tab} {s v : ℕ} {cs : List Cut}
    (h : goodMex (menu t s cs) v = true) :
    (∀ c ∈ cs, (s &&& c.mask) = c.mask → sum t s c.ps < 16 ∧ sum t s c.ps ≠ v) ∧
    (∀ k < v, ∃ c ∈ cs, (s &&& c.mask) = c.mask ∧ sum t s c.ps = k) := by
  simp only [goodMex, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have bit (k : ℕ) (hk : k ≤ v) : (menu t s cs).testBit k = decide (k < v) := by
    have eq := congrArg (fun n : ℕ => n.testBit k) h.2
    simpa only [Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      decide_eq_true (Nat.lt_succ_of_le hk), Bool.and_true] using eq
  constructor
  · intro c hc hm
    have present := (menu_bit (t := t) (s := s) (k := sum t s c.ps) (cs := cs)).mpr
      ⟨c,hc,hm,rfl⟩
    constructor
    · by_contra! bad
      have bound : menu t s cs < 2 ^ sum t s c.ps :=
        lt_of_lt_of_le (show menu t s cs < 2 ^ 16 from h.1)
          (Nat.pow_le_pow_right (by decide) bad)
      rw [Nat.testBit_eq_false_of_lt bound] at present
      contradiction
    · intro eq
      rw [eq, bit v le_rfl] at present
      simp at present
  · intro k hk
    exact menu_bit.mp (by rw [bit k hk.le, decide_eq_true hk])

end PAK.Tree
