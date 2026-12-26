import Lax512824Proofs.GT.RowBlocks
import Lax512824Proofs.GT.Ends
import Lax512824Proofs.GT.Base

/-! The nine consecutive rows of a box and the row of a midpoint, whose
unique destination determines the single block that needs a scan. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
variable {I : Type} {F : Fields I} {z : Pads I} {a : I → List Bool} {f : Matrix}

theorem boxRows_ok (h : Fits F a f) (hz : FitsPads z a f) (b : Pair I) :
    (boxRows F z b).eval a = (boxRoles (pair a b)).flatMap (row f) := by
  rw [boxRows, rowTag_order, join_eval_rows, boxRoles]
  simp only [List.flatMap_map]
  apply List.flatMap_congr
  intro src _
  exact box_row_block hz (boxes_ok h) (ends_ok h false) b src

private theorem marker_scan (h : Fits F a f) (o : Cell I) :
    (base F (fun r y => one (intoMarker (o.up r) y))).eval a =
      (Printer.base f).map (fun x => Base.marker (cell a o) == x) := by
  rw [List.map_eq_flatMap]
  apply base_ok h
  intro J r w hr y _
  rw [one, Test.correct]
  apply congrArg (fun bit => [bit])
  apply Bool.eq_iff_iff.mpr
  cases y <;> simp [intoMarker, node, Test.constant, same_ok, cell_up _ _ hr]

private theorem bend_scan (h : Fits F a f) (o : Cell I) :
    (cells F false false (fun r y => one (same (o.up r) y))).eval a =
      (Printer.occurrences f false).map (fun t => cell a o == t) := by
  rw [List.map_eq_flatMap]
  apply cells_ok h false false
  intro J r w hr y _
  rw [one, Test.correct, same_ok, cell_up _ _ hr]

theorem midRow_ok (h : Fits F a f) (hz : FitsPads z a f) (e : End I) :
    (midRow F z e).eval a = midBits f (endSite true a e) := by
  cases e with
  | literal o =>
    rw [show endSite true a (.literal o) = .base (.marker (cell a o)) from rfl, marker_bits hz]
    simp only [midRow, join_cons, join_nil, Code.eval, marker_scan h, List.append_nil,
      List.append_assoc]
  | bend o =>
    rw [show endSite true a (.bend o) = .bend (cell a o) from rfl, turn_bits hz]
    simp only [midRow, join_cons, join_nil, Code.eval, bend_scan h, List.append_nil,
      List.append_assoc]
  | port t b =>
    rw [show endSite true a (.port t b) = .box (pair a b) (if t then .a else .b) by
      cases t <;> rfl, port_bits hz]
    simp only [midRow, join_cons, join_nil, Code.eval, box_block (boxes_ok h), List.append_nil,
      List.append_assoc]

end Lax512824Proofs.GeoStream
