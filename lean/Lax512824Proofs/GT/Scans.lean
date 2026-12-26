import Lax512824Proofs.GT.Counters

/-! A counter loop visits the selected lists in order, preserving the caller's
variables. Its output is the concatenation of the continuation outputs. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
variable {I : Type} {F : Fields I} {a : I → List Bool} {f : Matrix}

theorem in_scan {Y : Type} {n : Nat} {back : Bool} {g : Nat → List Y}
    {i : Nat} {y : Y} (hi : i < n) (hy : y ∈ g i) : y ∈ Printer.scan n back g := by
  cases back
  · exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hy⟩
  · rw [PrinterProof.scan_rev]
    exact List.mem_flatMap.mpr ⟨i, List.mem_reverse.mpr (List.mem_range.mpr hi), hy⟩

theorem stream_scan {X : Type → Type 1} {Y : Type}
    {read : ∀ {T : Type}, (T → List Bool) → X T → Y}
    (bound : I) (back : Bool) {n : Nat} (hn : (a bound).length = n)
    (body : Number (Option I) → Stream (Option I) X)
    {g : Nat → List Y}
    (hb : ∀ (b : Option I → List Bool), (∀ i, b (some i) = a i) →
        ∀ x : Number (Option I), x.value b < n → Runs (body x) b read (g (x.value b))) :
    Runs (fun k => scan bound back fun x => body x (fun r y => k (r ∘ some) y))
      a read (Printer.scan n back g) := by
  intro k K hk
  subst n
  rw [scan_ok a bound back _ (fun i => (g i).flatMap K)]
  · simp only [Printer.scan, List.flatMap_assoc]
  intro b hb' x hx
  apply hb b hb' x hx (fun r y => k (r ∘ some) y)
  intro A r c hr y hy
  exact hk (r ∘ some) c (fun j => (hr _).trans (hb' j)) y (in_scan hx hy)

private theorem singleton_cell {o : Cell I} {t : Occ} {u : Test I} {p : Bool}
    (he : cell a o = t) (hp : u.value a = p) :
    Runs (fun k => guardOut u (k id o)) a cell (if p then [t] else []) := by
  intro k K hk
  subst t
  rw [guard_ok, hp]
  cases p
  · rfl
  · simpa using hk id a (fun _ => rfl) o List.mem_cons_self

theorem rows_ok (h : Fits F a f) (back : Bool) (c : Number I) :
    Runs (rows F back c) a cell (Printer.rows f back (c.value a)) := by
  apply stream_scan (X := Cell) (read := cell) F.rows back h.2.1 (fun j k =>
    guardOut (bitAt (F.up some) j (c.rename some)) (k id ⟨j,c.rename some⟩))
  intro b hb j _
  apply singleton_cell
  · simp only [cell, rn _ _ hb]
  · rw [bitAt_ok (h.up some hb), rn _ _ hb]

theorem cols_ok (h : Fits F a f) (back : Bool) (j : Number I) :
    Runs (cols F back j) a cell (Printer.cols f back (j.value a)) := by
  apply stream_scan (X := Cell) (read := cell) F.width back h.2.2.1 (fun c k =>
    guardOut (bitAt (F.up some) (j.rename some) c) (k id ⟨j.rename some,c⟩))
  intro b hb c _
  apply singleton_cell
  · simp only [cell, rn _ _ hb]
  · rw [bitAt_ok (h.up some hb), rn _ _ hb]

theorem cells_ok (h : Fits F a f) (byCol back : Bool) :
    Runs (cells F byCol back) a cell
      (if byCol then Printer.byColumn f back else Printer.occurrences f back) := by
  cases byCol
  · apply stream_scan F.rows back h.2.1 (cols (F.up some) back)
    intro b hb j _
    exact cols_ok (h.up some hb) back j
  · apply stream_scan F.width back h.2.2.1 (rows (F.up some) back)
    intro b hb c _
    exact rows_ok (h.up some hb) back c

end Lax512824Proofs.GeoStream
