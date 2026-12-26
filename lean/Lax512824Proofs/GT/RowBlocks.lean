import Lax512824Proofs.GT.RowBits
import Lax512824Proofs.GT.EndsLists

/-! Single nonzero blocks. A comparison with the box name picks its nine
bits. Of the nine rows of a box, only the two exits scan gap sources. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
variable {I : Type} {F : Fields I} {z : Pads I} {a : I → List Bool} {f : Matrix}

theorem box_block (hb : Runs (boxes F) a pair (Printer.boxes f))
    (b : Pair I) (hit : List Bool) :
    (boxes F fun r y =>
      Code.when (sameBox (b.up r) y) (.literal hit) (.literal (nine []))).eval a =
    (Printer.boxes f).flatMap (fun d => if pair a b == d then hit else nine []) := by
  apply hb
  intro J r w hr y _
  rw [Code.eval_when, sameBox_ok, pair_up _ _ hr]
  rfl

private theorem exit_test (a : I → List Bool) (b : Pair I) (h : Bool) (e : End I) :
    (fromPort h b e).value a =
      (Site.box (pair a b) (if h then .g else .h) == endSite false a e) := by
  apply Bool.eq_iff_iff.mpr
  cases e with
  | port t c => cases h <;> cases t <;> simp [fromPort, endSite, sameBox_ok, Test.constant]
  | _ => simp [fromPort, endSite, Test.constant]

private theorem exit_block
    (he : Runs (ends F false) a (endSite false) ((Printer.links f).map Prod.fst))
    (b : Pair I) (h : Bool) :
    (ends F false fun r e => one (fromPort h (b.up r) e)).eval a =
      (Printer.links f).map (fun g => Site.box (pair a b) (if h then .g else .h) == g.1) := by
  refine (he _ (fun s => [Site.box (pair a b) (if h then .g else .h) == s]) ?_).trans ?_
  · intro J r w hr e _
    rw [one, Test.correct, exit_test, pair_up _ _ hr]
  · simp only [← List.map_eq_flatMap, List.map_map, Function.comp_def]

private theorem no_exit_block (hz : FitsPads z a f) (c : Box) (src : Part)
    (ng : src ≠ .g) (nh : src ≠ .h) :
    a z.mids = (Printer.links f).map (fun g => Site.box c src == g.1) := by
  rw [hz.2.2.2, ← List.map_const]
  apply List.map_congr_left
  intro g hg
  have h := (links_kind hg).1
  apply Eq.symm
  apply beq_eq_false_iff_ne.mpr
  intro he
  rw [← he] at h
  cases src <;> contradiction

theorem box_row_block (hz : FitsPads z a f)
    (hb : Runs (boxes F) a pair (Printer.boxes f))
    (he : Runs (ends F false) a (endSite false) ((Printer.links f).map Prod.fst))
    (b : Pair I) (src : Part) :
    (boxRow F z b (rowTag src).2 (rowTag src).1).eval a =
      row f (.site (.box (pair a b) src)) := by
  rw [box_bits hz]
  unfold boxRow
  simp only [join_cons, join_nil, Code.eval, List.append_nil, box_block hb, List.append_assoc]
  congr 1
  congr 1
  congr 1
  cases src
  case g => exact exit_block he b true
  case h => exact exit_block he b false
  all_goals exact no_exit_block hz _ _ (by decide) (by decide)

end Lax512824Proofs.GeoStream
