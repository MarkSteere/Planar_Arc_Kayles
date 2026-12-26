import Lax512824Proofs.GeoRoles.PrintRank
import Lax512824Proofs.GeoRoles.PrintSpec
import Lax512824Proofs.GeoRoles.PrinterCompare

/-! Applying Claude's comparison lemmas to the proved order of the base roles. -/
namespace Lax512824Proofs.GeoRoles.PrinterProof

theorem r0 (f : Matrix) :
    ∀ o ∈ f.occurrences, Printer.forward o = increasing f.order o :=
  PrinterCompare.astra_R0 f (r2 f)

theorem s1 (f : Matrix) :
    ∀ v ∈ f.occurrences, ∀ h ∈ f.occurrences, Printer.crossing v h = crosses f.order v h :=
  PrinterCompare.astra_S1 f (r1 f) (r2 f) (r3 f)

/-- The key on a horizontal leg is the later end, on a vertical leg the earlier end. -/
private theorem key_iff (f : Matrix) {t u : Occ} (ht : t ∈ f.occurrences)
    (hu : u ∈ f.occurrences) (h : Bool) :
    Printer.before ((if h then Printer.high else Printer.low) t)
      ((if h then Printer.high else Printer.low) u) = true ↔
      (if h then rightRank f.order t else leftRank f.order t) <
      (if h then rightRank f.order u else leftRank f.order u) := by
  have h2 := (PrinterCompare.mineR2_iff f).mp (r2 f)
  obtain ⟨pp, mp, pm, mm⟩ := PrinterCompare.before_iff f
    ((PrinterCompare.mineR1_iff f).mp (r1 f)) h2 ((PrinterCompare.mineR3_iff f).mp (r3 f)) ht hu
  obtain ⟨lt, rt, _⟩ := PrinterCompare.ranks_of_R2 f h2 ht
  obtain ⟨lu, ru, _⟩ := PrinterCompare.ranks_of_R2 f h2 hu
  rw [lt, rt, lu, ru]
  cases h <;> simp only [Bool.false_eq_true, ↓reduceIte, PrinterCompare.low_eq, PrinterCompare.high_eq]
  all_goals
    by_cases a : t.col % 2 = 1 <;> by_cases b : u.col % 2 = 1 <;>
      simp only [PrinterCompare.lowEnd, PrinterCompare.highEnd, a, b, ↓reduceIte, pp, mp, pm, mm]

theorem ahead_iff (f : Matrix) {o t u : Occ} (ho : o ∈ f.occurrences)
    (ht : t ∈ f.occurrences) (hu : u ∈ f.occurrences) (h : Bool) :
    Printer.ahead o h t u = true ↔
    (if increasing f.order o then
      (if h then rightRank f.order t else leftRank f.order t) <
      (if h then rightRank f.order u else leftRank f.order u)
    else
      (if h then rightRank f.order u else leftRank f.order u) <
      (if h then rightRank f.order t else leftRank f.order t)) := by
  unfold Printer.ahead
  rw [r0 f o ho]
  dsimp only
  split
  · exact key_iff f ht hu h
  · exact key_iff f hu ht h

theorem ahead_asymm (f : Matrix) {o t u : Occ} (ho : o ∈ f.occurrences)
    (ht : t ∈ f.occurrences) (hu : u ∈ f.occurrences) (h : Bool) :
    Printer.ahead o h t u = true → Printer.ahead o h u t ≠ true := by
  rw [ahead_iff f ho ht hu h, ne_eq, ahead_iff f ho hu ht h]
  split <;> omega

end Lax512824Proofs.GeoRoles.PrinterProof
