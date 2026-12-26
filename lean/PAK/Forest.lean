import PAK.Partition
import PAK.Menu
import PAK.Edges

/-! Soundness of the packed value table. All child lookups are checked against
the entire requested vertex mask. A missing key produces the invalid score 16.
The induction is by the number of actual vertices, independent of table order. -/
namespace PAK.Tree
open Data Lax783278.ArcKayles Lax783278.Grundy Lax366914Proofs
variable {r : Row} {c : Cert} {t : Tab} {s m u v h : ℕ} {e : Cut}

def top (r : Row) := 2 ^ r.n - 1
def rest (r : Row) (m : ℕ) := top r ^^^ (top r &&& m)

theorem bits_top (hr : r.n ≤ 43) : bits (top r) = full r := by
  ext i
  simp [top, full, Nat.testBit_two_pow_sub_one]
  omega

theorem leftover {s : ℕ} (hs : bits s ⊆ full r) (m : ℕ) :
    bits s ∩ bits (rest r m) = bits s \ bits m := by
  ext i
  by_cases hi : i ∈ bits s
  · have h := Finset.mem_range.mp (hs hi)
    have hl := (mem_bits.mp hi).1
    simp [rest, top, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, h, hl]
  · simp [hi]

theorem single (s u : ℕ) : bits s \ bits (2 ^ u) = (bits s).erase u := by
  ext i
  simp only [Finset.mem_sdiff, mem_bits, Finset.mem_erase, Nat.testBit_two_pow, decide_eq_true_eq]
  grind

theorem pair (s u v : ℕ) :
    bits s \ bits (2 ^ u ||| 2 ^ v) = remove (bits s) u v := by
  ext i
  simp only [Finset.mem_sdiff, mem_bits, remove, Finset.mem_erase, Nat.testBit_or,
    Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
  grind

theorem empty (r : Row) : sg r ∅ = 0 := by
  unfold sg
  rw [recurrence]
  apply SG.mex_eq
  · simp [moves]
  · simp

theorem split_value {ps : List ℕ} (hp : Split r ps)
    (valid : sum t s ps < 16)
    (ih : ∀ p ∈ ps, sg r (bits (s &&& p)) = t.score (s &&& p)) :
    sg r (bits s ∩ covered ps) = sum t s ps := by
  induction ps with
  | nil => simp [covered, sum, empty]
  | cons p ps ind =>
    obtain ⟨dis, sep, hp⟩ := hp
    have sc : t.score (s &&& p) < 16 ∧ sum t s ps < 16 := by
      rw [sum] at valid
      split at valid
      · rename_i ok
        simpa using ok
      · omega
    have eq := ih p (by simp)
    rw [bits_and] at eq
    have tail := ind hp sc.2 (fun a ha => ih a (List.mem_cons_of_mem _ ha))
    rw [covered, Finset.inter_union_distrib_left, sum, if_pos (by simp [sc.1, sc.2])]
    unfold sg at *
    rw [independent, eq, tail]
    · exact dis.mono Finset.inter_subset_right Finset.inter_subset_right
    · exact fun i hi j hj => sep i (Finset.mem_inter.mp hi).2 j (Finset.mem_inter.mp hj).2

theorem covered_mem {ps : List ℕ} {p : ℕ} (hp : p ∈ ps) : bits p ⊆ covered ps := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    rw [covered]
    rcases List.mem_cons.mp hp with rfl | h
    · exact Finset.subset_union_left
    · exact (ih h).trans Finset.subset_union_right

/-- Static decomposition used for a cut, valid even after restricting
to a smaller set of vertices. -/
def Plan (r : Row) (e : Cut) : Prop :=
  covered e.ps = bits (rest r e.mask) ∧ Split r e.ps

theorem cut_value (hs : bits s ⊆ full r) (pe : Plan r e)
    (ok : sum t s e.ps < 16)
    (ih : ∀ m, bits m ⊆ bits s \ bits e.mask → t.score m < 16 →
      sg r (bits m) = t.score m) :
    sg r (bits s \ bits e.mask) = sum t s e.ps := by
  have eq : bits s ∩ covered e.ps = bits s \ bits e.mask := by
    rw [pe.1, leftover hs]
  rw [← eq]
  apply split_value pe.2 ok
  intro p hp
  apply ih _ _ (sum_lt _ _ _ ok p hp)
  rw [bits_and, ← eq]
  exact Finset.inter_subset_inter (Finset.Subset.refl _) (covered_mem hp)

structure Verified (r : Row) (c : Cert) (h : ℕ) : Prop where
  positive : 0 < c.t.n
  cells : Cells c r.x h 0 c.t.n
  edges : Covers r c
  plans : ∀ e ∈ c.edges, Plan r e

theorem menu_ok (a : Verified r c h) (hv : c.t.score s < 16) :
    goodMex (menu c.t s c.edges) (c.t.score s) = true :=
  (Bool.and_eq_true _ _ |>.mp (cell_sound a.positive a.cells hv)).1

/-- No value is trusted. Correctness at a key follows from correctness at
strictly smaller vertex sets and the checked mex condition for that key. -/
theorem score_value (a : Verified r c h) (hs : bits s ⊆ full r)
    (hv : c.t.score s < 16) : sg r (bits s) = c.t.score s := by
  induction hn : (bits s).card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    obtain ⟨no, yes⟩ := mex_spec (menu_ok a hv)
    have child {u v : ℕ} (hm : (u,v) ∈ moves (graph r) (bits s))
        {e : Cut} (he : e ∈ c.edges) (live : s &&& e.mask = e.mask)
        (pairEq : e.mask = (2 ^ u ||| 2 ^ v)) :
        value (graph r) (remove (bits s) u v) = sum c.t s e.ps := by
      change sg r (remove (bits s) u v) = _
      have hr : bits s \ bits e.mask = remove (bits s) u v := by rw [pairEq, pair]
      rw [← hr]
      apply cut_value hs (a.plans e he) (no e he live).1
      intro m sub ok
      have lt : (bits m).card < n := by
        rw [← hn]
        rw [hr] at sub
        exact lt_of_le_of_lt (Finset.card_le_card sub) (smaller _ hm)
      exact ih _ lt (sub.trans (Finset.sdiff_subset.trans hs)) ok rfl
    unfold sg
    rw [recurrence]
    apply SG.mex_eq
    · intro hin
      obtain ⟨⟨u,v⟩, hm, eq⟩ := Finset.mem_image.mp hin
      obtain ⟨e,he,live,heq⟩ := from_move a.edges hm
      exact (no e he live).2 ((child hm he live heq).symm.trans eq)
    · intro k hk
      obtain ⟨e,he,live,eq⟩ := yes k hk
      obtain ⟨u,v,hm,heq⟩ := to_move a.edges he live
      exact Finset.mem_image.mpr ⟨(u,v),hm,(child hm he live heq).trans eq⟩

theorem sum_value (a : Verified r c h) (hs : bits s ⊆ full r) (pe : Plan r e)
    (ok : sum c.t s e.ps < 16) : sg r (bits s \ bits e.mask) = sum c.t s e.ps :=
  cut_value hs pe ok fun _ sub => score_value a (sub.trans (Finset.sdiff_subset.trans hs))

end PAK.Tree
