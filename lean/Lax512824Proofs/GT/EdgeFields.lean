import Lax512824Proofs.GT.Common

/-! The adjacency test skips unmarked entries of the row or column. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles Lax434930Proofs.InclusionAux.TimeHelpers.Streaming

variable {I : Type} {F : Fields I} {a : I → List Bool} {f : Matrix}

theorem rowBetween_ok (h : Fits F a f) (o t : Cell I) :
    (!(rowBetween F o t).value a) = Printer.noRowBetween f (cell a o) (cell a t) := by
  simp [rowBetween, anyIndex, Test.exists, Test.lt, Test.and, bitAt, Fields.up,
    Test.input, Number.add, Number.mul, Number.length, Number.rename, extend, cell,
    Printer.noRowBetween, Printer.hit, h.1, h.2.1, h.2.2.1]
  congr 1
  funext k
  apply Bool.eq_iff_iff.mpr
  simp
  intro _
  exact decide_eq_true_iff.symm

theorem colBetween_ok (h : Fits F a f) (o t : Cell I) :
    (!(colBetween F o t).value a) = Printer.noColBetween f (cell a o) (cell a t) := by
  simp [colBetween, anyIndex, Test.exists, Test.lt, Test.and, bitAt, Fields.up,
    Test.input, Number.add, Number.mul, Number.length, Number.rename, extend, cell,
    Printer.noColBetween, Printer.hit, h.1, h.2.2.1]
  congr 1
  funext k
  apply Bool.eq_iff_iff.mpr
  simp
  intro _
  exact decide_eq_true_iff.symm

theorem laterRow_ok (h : Fits F a f) (o : Cell I) :
    (laterRow F o).value a =
      (List.range f.count).any fun j => decide ((cell a o).row < j) && Printer.hit f j (cell a o).col := by
  simp [laterRow, anyIndex, Test.exists, Test.lt, Test.and, bitAt, Fields.up,
    Test.input, Number.add, Number.mul, Number.length, Number.rename, extend, cell,
    Printer.hit, h.1, h.2.1, h.2.2.1]
  congr 1

end Lax512824Proofs.GeoStream
