import Lax512824Proofs.GeoRoles.PrinterList
import Lax512824Proofs.GeoRoles.Ranks

/-!
Comparison lemmas for the ordering rules of the printer, contributed by Claude.
The test form of a rule says that a Boolean test of the printer agrees with the base order.
The explicit form states the rule by rows, columns and parities, or by ranks of the four ends.

Part 1 compares the test form of the order statements R0 to R3 with their explicit form.
R0 to R3 are equivalent form by form, for every order.

Part 2 shows that R0 and S1 in the test form follow from R1, R2 and R3 in the test form.
The theorems astra_R0 and astra_S1 state R0 and S1 in the test form at one matrix.
-/
namespace Lax512824Proofs.GeoRoles.PrinterCompare
open Lax512824Proofs.GeoRoles Lax512824Proofs.GeoRoles.DrawingReview

/-! ## Part 1.  The two forms -/

/-- The earlier and the later end of a return, stated by the parity of the column. -/
def lowEnd (o : Occ) : Base := if o.col % 2 = 1 then .marker o else .pick o
def highEnd (o : Occ) : Base := if o.col % 2 = 1 then .pick o else .marker o

theorem low_eq (o : Occ) : Printer.low o = lowEnd o := by
  unfold Printer.low lowEnd Printer.positive
  by_cases h : o.col % 2 = 1 <;> simp [h]

theorem high_eq (o : Occ) : Printer.high o = highEnd o := by
  unfold Printer.high highEnd Printer.positive
  by_cases h : o.col % 2 = 1 <;> simp [h]

/-- R0.  The test form and the explicit form. -/
theorem r0 (r : Order) (o : Occ) :
    (Printer.forward o = increasing r o) ↔ (increasing r o = true ↔ o.col % 2 = 0) := by
  unfold Printer.forward
  cases h : increasing r o <;> simp

/-- R1. -/
theorem r1 (r : Order) (o t : Occ) :
    (Printer.rowFirst o t = true ↔ r.idxOf (.pick o) < r.idxOf (.pick t)) ↔
    (r.idxOf (.pick o) < r.idxOf (.pick t) ↔
      o.row < t.row ∨ (o.row = t.row ∧ o.col < t.col)) := by
  unfold Printer.rowFirst
  rw [decide_eq_true_iff]
  exact Iff.comm

/-- R2. -/
theorem r2 (r : Order) (o t : Occ) :
    (Printer.positive o = true ↔ r.idxOf (.marker o) < r.idxOf (.pick t)) ↔
    (r.idxOf (.marker o) < r.idxOf (.pick t) ↔ o.col % 2 = 1) := by
  unfold Printer.positive
  rw [beq_iff_eq]
  exact Iff.comm

/-- The Boolean test for two markers says what the three cases of R3 say. -/
theorem markerFirst_iff (o t : Occ) :
    Printer.markerFirst o t = true ↔
      ((o.col % 2 = 1 ∧ t.col % 2 = 0) ∨
       (o.col % 2 = 1 ∧ t.col % 2 = 1 ∧ (o.col < t.col ∨ (o.col = t.col ∧ o.row < t.row))) ∨
       (o.col % 2 = 0 ∧ t.col % 2 = 0 ∧ (t.col < o.col ∨ (o.col = t.col ∧ t.row < o.row)))) := by
  unfold Printer.markerFirst Printer.positive Printer.colFirst
  rcases Nat.mod_two_eq_zero_or_one o.col with ho | ho <;>
  rcases Nat.mod_two_eq_zero_or_one t.col with ht | ht <;>
  simp [ho, ht] <;> omega

/-- R3. -/
theorem r3 (r : Order) (o t : Occ) :
    (Printer.markerFirst o t = true ↔ r.idxOf (.marker o) < r.idxOf (.marker t)) ↔
    (r.idxOf (.marker o) < r.idxOf (.marker t) ↔
      (o.col % 2 = 1 ∧ t.col % 2 = 0) ∨
      (o.col % 2 = 1 ∧ t.col % 2 = 1 ∧ (o.col < t.col ∨ (o.col = t.col ∧ o.row < t.row))) ∨
      (o.col % 2 = 0 ∧ t.col % 2 = 0 ∧ (t.col < o.col ∨ (o.col = t.col ∧ t.row < o.row)))) := by
  rw [markerFirst_iff]
  exact Iff.comm

/-- R1 to R3 in the explicit form at one matrix. -/
def MineR1 (f : Matrix) : Prop := ∀ o ∈ f.occurrences, ∀ t ∈ f.occurrences,
  (f.order.idxOf (.pick o) < f.order.idxOf (.pick t) ↔
    o.row < t.row ∨ (o.row = t.row ∧ o.col < t.col))

def MineR2 (f : Matrix) : Prop := ∀ o ∈ f.occurrences, ∀ t ∈ f.occurrences,
  (f.order.idxOf (.marker o) < f.order.idxOf (.pick t) ↔ o.col % 2 = 1)

def MineR3 (f : Matrix) : Prop := ∀ o ∈ f.occurrences, ∀ t ∈ f.occurrences,
  (f.order.idxOf (.marker o) < f.order.idxOf (.marker t) ↔
    (o.col % 2 = 1 ∧ t.col % 2 = 0) ∨
    (o.col % 2 = 1 ∧ t.col % 2 = 1 ∧ (o.col < t.col ∨ (o.col = t.col ∧ o.row < t.row))) ∨
    (o.col % 2 = 0 ∧ t.col % 2 = 0 ∧ (t.col < o.col ∨ (o.col = t.col ∧ t.row < o.row))))

/-- R1 to R3 in the test form at one matrix. -/
def AstraR1 (f : Matrix) : Prop := ∀ o ∈ f.occurrences, ∀ t ∈ f.occurrences,
  (Printer.rowFirst o t = true ↔ f.order.idxOf (.pick o) < f.order.idxOf (.pick t))

def AstraR2 (f : Matrix) : Prop := ∀ o ∈ f.occurrences, ∀ t ∈ f.occurrences,
  (Printer.positive o = true ↔ f.order.idxOf (.marker o) < f.order.idxOf (.pick t))

def AstraR3 (f : Matrix) : Prop := ∀ o ∈ f.occurrences, ∀ t ∈ f.occurrences,
  (Printer.markerFirst o t = true ↔ f.order.idxOf (.marker o) < f.order.idxOf (.marker t))

theorem mineR1_iff (f : Matrix) : AstraR1 f ↔ MineR1 f :=
  ⟨fun a o ho t ht => (r1 f.order o t).mp (a o ho t ht),
   fun m o ho t ht => (r1 f.order o t).mpr (m o ho t ht)⟩

theorem mineR2_iff (f : Matrix) : AstraR2 f ↔ MineR2 f :=
  ⟨fun a o ho t ht => (r2 f.order o t).mp (a o ho t ht),
   fun m o ho t ht => (r2 f.order o t).mpr (m o ho t ht)⟩

theorem mineR3_iff (f : Matrix) : AstraR3 f ↔ MineR3 f :=
  ⟨fun a o ho t ht => (r3 f.order o t).mp (a o ho t ht),
   fun m o ho t ht => (r3 f.order o t).mpr (m o ho t ht)⟩

/-! ## Part 2.  R0 and S1 from R1, R2 and R3 -/

/-- The rank-free comparison of two ends agrees with the ranks.  The third case, a pick against
a marker, is not one of R1 to R3.  It follows from R2 and the distinct ranks. -/
theorem before_iff (f : Matrix) (R1 : MineR1 f) (R2 : MineR2 f) (R3 : MineR3 f)
    {o t : Occ} (ho : o ∈ f.occurrences) (ht : t ∈ f.occurrences) :
    (Printer.before (.pick o) (.pick t) = true ↔
      f.order.idxOf (.pick o) < f.order.idxOf (.pick t)) ∧
    (Printer.before (.marker o) (.pick t) = true ↔
      f.order.idxOf (.marker o) < f.order.idxOf (.pick t)) ∧
    (Printer.before (.pick o) (.marker t) = true ↔
      f.order.idxOf (.pick o) < f.order.idxOf (.marker t)) ∧
    (Printer.before (.marker o) (.marker t) = true ↔
      f.order.idxOf (.marker o) < f.order.idxOf (.marker t)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Printer.rowFirst o t = true ↔ _
    unfold Printer.rowFirst
    rw [decide_eq_true_iff]
    exact (R1 o ho t ht).symm
  · show Printer.positive o = true ↔ _
    unfold Printer.positive
    rw [beq_iff_eq]
    exact (R2 o ho t ht).symm
  · show (!Printer.positive t) = true ↔ _
    have hne : f.order.idxOf (.pick o) ≠ f.order.idxOf (.marker t) := by
      intro he
      cases rank_inj (f.pick_mem ho) (f.marker_mem ht) he
    have h2 := R2 t ht o ho
    unfold Printer.positive
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro hodd
      have : ¬ f.order.idxOf (.marker t) < f.order.idxOf (.pick o) := fun hlt => hodd (h2.mp hlt)
      omega
    · intro hlt hodd
      have := h2.mpr hodd
      omega
  · show Printer.markerFirst o t = true ↔ _
    rw [markerFirst_iff]
    exact (R3 o ho t ht).symm

/-- The crossing test of the printer, in ranks of the four ends. -/
theorem crossing_iff (f : Matrix) (R1 : MineR1 f) (R2 : MineR2 f) (R3 : MineR3 f)
    {v h : Occ} (hv : v ∈ f.occurrences) (hh : h ∈ f.occurrences) :
    Printer.crossing v h = true ↔
      f.order.idxOf (lowEnd v) < f.order.idxOf (lowEnd h) ∧
      f.order.idxOf (lowEnd h) < f.order.idxOf (highEnd v) ∧
      f.order.idxOf (highEnd v) < f.order.idxOf (highEnd h) := by
  obtain ⟨pp, mp, pm, mm⟩ := before_iff f R1 R2 R3 hv hh
  obtain ⟨pp', mp', pm', mm'⟩ := before_iff f R1 R2 R3 hh hv
  unfold Printer.crossing
  rw [low_eq, low_eq, high_eq, high_eq]
  simp only [Bool.and_eq_true, and_assoc]
  unfold lowEnd highEnd
  by_cases a : v.col % 2 = 1 <;> by_cases b : h.col % 2 = 1 <;>
    simp only [a, b, ↓reduceIte, pp, mp, pm, mm, pp', mp', pm', mm']

/-- From R2:  the earlier end of a return is lowEnd, the later end is highEnd, and the return is
increasing exactly for an even column. -/
theorem ranks_of_R2 (f : Matrix) (R2 : MineR2 f) {o : Occ} (ho : o ∈ f.occurrences) :
    leftRank f.order o = f.order.idxOf (lowEnd o) ∧
    rightRank f.order o = f.order.idxOf (highEnd o) ∧
    (increasing f.order o = true ↔ o.col % 2 = 0) := by
  have hne : f.order.idxOf (.pick o) ≠ f.order.idxOf (.marker o) := by
    intro he
    cases rank_inj (f.pick_mem ho) (f.marker_mem ho) he
  have h2 := R2 o ho o ho
  unfold leftRank rightRank increasing lowEnd highEnd
  by_cases p : o.col % 2 = 1
  · have := h2.mpr p
    simp only [p, ↓reduceIte, decide_eq_true_eq]
    omega
  · have : ¬ f.order.idxOf (.marker o) < f.order.idxOf (.pick o) := fun h => p (h2.mp h)
    simp only [p, ↓reduceIte, decide_eq_true_eq]
    omega

/-- S1 in the explicit form at one matrix, from R2. -/
theorem mineS1_of_R2 (f : Matrix) (R2 : MineR2 f) :
    ∀ v ∈ f.occurrences, ∀ h ∈ f.occurrences,
      (crosses f.order v h = true ↔
        f.order.idxOf (lowEnd v) < f.order.idxOf (lowEnd h) ∧
        f.order.idxOf (lowEnd h) < f.order.idxOf (highEnd v) ∧
        f.order.idxOf (highEnd v) < f.order.idxOf (highEnd h)) := by
  intro v hv h hh
  obtain ⟨lv, rv, _⟩ := ranks_of_R2 f R2 hv
  obtain ⟨lh, rh, _⟩ := ranks_of_R2 f R2 hh
  unfold crosses
  rw [decide_eq_true_iff, lv, rv, lh, rh]

/-- R0 in the test form at one matrix, from R2 in the test form at that matrix. -/
theorem astra_R0 (f : Matrix) (R2 : AstraR2 f) :
    ∀ o ∈ f.occurrences, Printer.forward o = increasing f.order o := by
  intro o ho
  exact (r0 f.order o).mpr (ranks_of_R2 f ((mineR2_iff f).mp R2) ho).2.2

/-- S1 in the test form at one matrix, from R1, R2 and R3 in the test form at that matrix. -/
theorem astra_S1 (f : Matrix) (R1 : AstraR1 f) (R2 : AstraR2 f) (R3 : AstraR3 f) :
    ∀ v ∈ f.occurrences, ∀ h ∈ f.occurrences, Printer.crossing v h = crosses f.order v h := by
  intro v hv h hh
  have m1 := (mineR1_iff f).mp R1
  have m2 := (mineR2_iff f).mp R2
  have m3 := (mineR3_iff f).mp R3
  exact Bool.eq_iff_iff.mpr
    ((crossing_iff f m1 m2 m3 hv hh).trans (mineS1_of_R2 f m2 v hv h hh).symm)

end Lax512824Proofs.GeoRoles.PrinterCompare
