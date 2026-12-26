import Lax512824Proofs.GT.Common

/-! Evaluating reads, tests and bounded counters, including the backwards traversal. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
variable {I : Type} {F : Fields I} {a : I → List Bool} {f : Matrix}

theorem oddAt_ok (h : Fits F a f) (c : Number I) (hc : c.value a < 4 * f.rounds) :
    (oddAt F c).value a = (c.value a % 2 == 1) := h.2.2.2.2 _ hc

theorem bitAt_ok (h : Fits F a f) (j c : Number I) :
    (bitAt F j c).value a = Printer.hit f (j.value a) (c.value a) := by
  simp only [bitAt, Test.input, Number.add, Number.mul, Number.length, h.1, h.2.2.1, Printer.hit]

theorem column_ok (a : I → List Bool) (v : Number I) (p : Bool) :
    (column v p).value a = Printer.column (v.value a) p := by
  cases p <;> simp [column, twice, succN, Number.add, Number.constant, Printer.column, two_mul]

theorem anyIndex_ok (a : I → List Bool) (bound : I) (body : Number (Option I) → Test (Option I))
    (K : Nat → Bool) (hk : ∀ (b : Option I → List Bool), (∀ i, b (some i) = a i) →
    ∀ x : Number (Option I), (body x).value b = K (x.value b)) :
    (anyIndex bound body).value a = (List.range (a bound).length).any K := by
  simp only [anyIndex, Test.exists, Number.length]
  congr 1
  funext i
  simpa [Number.length, extend] using hk (extend a (List.replicate i true)) (fun _ => rfl) (.length none)

theorem hasRow_ok (h : Fits F a f) (c : Number I) :
    (hasRow F c).value a = (List.range f.count).any fun j => Printer.hit f j (c.value a) := by
  simp [hasRow, anyIndex, Test.exists, bitAt, Fields.up, Test.input, Number.add, Number.mul,
    Number.length, Number.rename, extend, Printer.hit, h.1, h.2.1, h.2.2.1]

theorem hasCol_ok (h : Fits F a f) (j : Number I) :
    (hasCol F j).value a = (List.range (4 * f.rounds)).any (Printer.hit f (j.value a)) := by
  rw [← h.2.2.1]
  apply anyIndex_ok
  intro b hb x
  rw [bitAt_ok (h.up some hb), rn _ _ hb]

theorem earlierRow_ok (h : Fits F a f) (o : Cell I) :
    (earlierRow F o).value a = Printer.earlierRow f (cell a o) := by
  simp [earlierRow, anyIndex, Test.exists, Test.lt, Test.and, bitAt, Fields.up, Test.input,
    Number.add, Number.mul, Number.length, Number.rename, extend, cell, Printer.earlierRow,
    Printer.hit, h.1, h.2.1, h.2.2.1]
  rfl

theorem earlierCol_ok (h : Fits F a f) (o : Cell I) :
    (earlierCol F o).value a = Printer.earlierCol f (cell a o) := by
  simp [earlierCol, anyIndex, Test.exists, Test.lt, Test.and, bitAt, Fields.up, Test.input,
    Number.add, Number.mul, Number.length, Number.rename, extend, cell, Printer.earlierCol,
    Printer.hit, h.1, h.2.2.1]
  rfl

theorem scan_ok (a : I → List Bool) (bound : I) (back : Bool)
    (body : Number (Option I) → Code (Option I)) (K : Nat → List Bool)
    (hk : ∀ (b : Option I → List Bool), (∀ i, b (some i) = a i) →
      ∀ x : Number (Option I), x.value b < (a bound).length → (body x).eval b = K (x.value b)) :
    (scan bound back body).eval a = Printer.scan (a bound).length back K := by
  unfold scan Printer.scan
  rw [Code.eval]
  apply List.flatMap_congr
  intro i hi
  have hl := List.mem_range.mp hi
  rw [hk _ (fun _ => rfl)]
  · cases back <;> simp [Number.length, Number.sub, Number.add, Number.constant, succN, extend]
  · cases back <;> simp [Number.length, Number.sub, Number.add, Number.constant, succN, extend] <;> omega

end Lax512824Proofs.GeoStream
