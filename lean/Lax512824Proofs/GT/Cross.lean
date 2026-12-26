import Lax512824Proofs.GT.Scans

/-! Column bounds justify parity lookups. Compare the program's four sign
cases with the endpoint order, then verify both nested occurrence scans. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles Lax434930Proofs.InclusionAux.TimeHelpers.Streaming

theorem col_bound {f : Matrix} {o : Occ} (ho : o ∈ f.occurrences) :
    o.col < 4 * f.rounds := by
  obtain ⟨_, _, hr⟩ := List.mem_flatMap.mp ho
  obtain ⟨_, h, rfl⟩ := List.mem_map.mp hr
  exact List.mem_range.mp (List.mem_filter.mp h).1

theorem cells_mem (f : Matrix) (byCol back : Bool) {o : Occ}
    (ho : o ∈ (if byCol then Printer.byColumn f back else Printer.occurrences f back)) :
    o ∈ f.occurrences := by
  cases byCol
  · cases back <;> simpa [PrinterProof.occ_eq, PrinterProof.occ_rev] using ho
  · have hm : o ∈ Printer.byColumn f false := by
      cases back <;> simpa [PrinterProof.by_col_rev] using ho
    change o ∈ (List.range (4 * f.rounds)).flatMap (Printer.rows f false) at hm
    obtain ⟨c,hc,hr⟩ := List.mem_flatMap.mp hm
    rw [PrinterProof.column_eq f c (List.mem_range.mp hc)] at hr
    exact (List.mem_filter.mp hr).1

variable {I : Type} {F : Fields I} {a : I → List Bool} {f : Matrix}

private theorem rowFirst_ok (a : I → List Bool) (v t : Cell I) :
    (rowFirst v t).value a = Printer.rowFirst (cell a v) (cell a t) := by
  apply Bool.eq_iff_iff.mpr
  simp [rowFirst, lex, Test.or, Test.lt, Test.and, Test.eq_value, Printer.rowFirst, cell]
  exact decide_eq_true_iff.symm

private theorem colFirst_ok (a : I → List Bool) (v t : Cell I) :
    (colFirst v t).value a = Printer.colFirst (cell a v) (cell a t) := by
  apply Bool.eq_iff_iff.mpr
  simp [colFirst, lex, Test.or, Test.lt, Test.and, Test.eq_value, Printer.colFirst, cell]
  exact decide_eq_true_iff.symm

theorem cross_ok (h : Fits F a f) (v t : Cell I)
    (hv : cell a v ∈ f.occurrences) (ht : cell a t ∈ f.occurrences) :
    (cross F v t).value a = Printer.crossing (cell a v) (cell a t) := by
  have pv : (oddAt F v.col).value a = Printer.positive (cell a v) :=
    oddAt_ok h v.col (col_bound hv)
  have pt : (oddAt F t.col).value a = Printer.positive (cell a t) :=
    oddAt_ok h t.col (col_bound ht)
  simp only [cross, alt, Test.or, Test.not, Test.and, rowFirst_ok, colFirst_ok, pv, pt]
  cases e : Printer.positive (cell a v) <;> cases d : Printer.positive (cell a t) <;>
    simp [Printer.crossing, Printer.low, Printer.high, Printer.before, Printer.markerFirst, e, d]

theorem boxes_ok (h : Fits F a f) : Runs (boxes F) a pair (Printer.boxes f) := by
  intro k K hk
  unfold boxes Printer.boxes
  dsimp only
  rw [List.flatMap_assoc]
  apply cells_ok h false false
  intro J r b hr v hv
  rw [List.flatMap_assoc]
  apply cells_ok (h.up r hr) false false
  intro L s c hs t ht
  have hrs (i : I) : c ((s ∘ r) i) = a i := (hs (r i)).trans (hr i)
  have hv' : cell c (v.up s) ∈ f.occurrences := by
    rw [cell_up v s hs]
    exact cells_mem f false false hv
  have ht' := cells_mem f false false ht
  rw [guard_ok, cross_ok (h.up (s ∘ r) hrs) _ _ hv' ht', cell_up v s hs]
  split
  · rename_i hc
    have hb : pair c ⟨v.up s,t⟩ ∈ Printer.boxes f := by
      simp only [pair, cell_up v s hs]
      refine List.mem_flatMap.mpr ⟨_, hv, List.mem_flatMap.mpr ⟨_, ht, ?_⟩⟩
      simp [hc]
    rw [hk (s ∘ r) c hrs _ hb]
    simp [pair, cell_up v s hs]
  · rfl

end Lax512824Proofs.GeoStream
