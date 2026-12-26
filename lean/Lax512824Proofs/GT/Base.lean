import Lax512824Proofs.GT.BaseLists
import Lax512824Proofs.GT.Scans

/-! A variable emits the front of its positive side and later the reversed
negative side. Each real row has a choice list. With no rows the selector
block still contains clause zero. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
variable {I : Type} {F : Fields I} {a : I → List Bool} {f : Matrix}

theorem side_ok (h : Fits F a f) (v : Number I) (hv : v.value a < 2 * f.rounds)
    (pos back : Bool) :
    Runs (side F v pos back) a node (Printer.side f (v.value a) pos back) := by
  unfold side Printer.side
  dsimp only
  apply BaseLists.eitherOrder
  · exact BaseLists.guard (oddAt_ok h v (by omega)) (BaseLists.single (.lead v pos))
  · rw [← column_ok a v pos]
    apply BaseLists.select (hasRow_ok h (column v pos))
    · apply BaseLists.flatten (rows_ok h back (column v pos)) (fun r o k =>
        let d := guardOut (earlierRow (F.up r) o) (k id (.between o))
        let m := k id (.marker o)
        if back then m.append d else d.append m)
      intro J r b hr o _
      exact BaseLists.eitherOrder back
        (BaseLists.guard (earlierRow_ok (h.up r hr) o) (BaseLists.single (.between o)))
        (BaseLists.single (.marker o))
    · exact BaseLists.single (.spare v pos)

theorem choices_ok (h : Fits F a f) (j : Number I) :
    Runs (choices F j) a node (Printer.choices f (j.value a)) := by
  unfold choices Printer.choices
  apply BaseLists.select (hasCol_ok h j)
  · apply BaseLists.flatten (cols_ok h false j) (fun r o k =>
      (guardOut (earlierCol (F.up r) o) (k id (.skipLiteral o))).append (k id (.pick o)))
    intro J r b hr o _
    exact BaseLists.append
      (BaseLists.guard (earlierCol_ok (h.up r hr) o) (BaseLists.single (.skipLiteral o)))
      (BaseLists.single (.pick o))
  · exact BaseLists.single (.empty j)

theorem base_ok (h : Fits F a f) : Runs (base F) a node (Printer.base f) := by
  unfold base Printer.base
  dsimp only
  apply BaseLists.append3
  · apply stream_scan F.vars false h.2.2.2.1 (fun v k =>
      let g := F.up some
      join [k id (.fork v), side g v true false k, k id (.merge v),
        guardOut (oddAt g v) (k id (.bridge v))])
    intro b hb v hv
    have fit := h.up some hb
    exact BaseLists.append4 (BaseLists.single (.fork v)) (side_ok fit v hv true false)
      (BaseLists.single (.merge v))
      (BaseLists.guard (oddAt_ok fit v (by omega)) (BaseLists.single (.bridge v)))
  · have none : (Test.eq (Number.length F.rows) zero).value a = (f.count == 0) := by
      apply Bool.eq_iff_iff.mpr
      simp [Test.eq_value, Number.length, zero, Number.constant, h.2.1]
    apply BaseLists.select none
    · exact BaseLists.single (.clause zero)
    · apply stream_scan F.rows false h.2.1 (fun j k =>
        let g := F.up some
        join [k id (.clause j), choices g j k,
          guardOut (Test.lt (succN j) (.length g.rows)) (k id (.skipClause j))])
      intro b hb j _
      have fit := h.up some hb
      have skip : (Test.lt (succN j) (.length (F.up some).rows)).value b =
          decide (j.value b + 1 < f.count) := by
        simp only [Test.lt, succN, Number.add, Number.constant, Number.length, fit.2.1]
      have z :=
        BaseLists.append3 (BaseLists.single (.clause j)) (choices_ok fit j)
          (BaseLists.guard skip (BaseLists.single (.skipClause j)))
      simp only [decide_eq_true_eq] at z
      exact z
  · apply stream_scan F.vars true h.2.2.2.1 (fun v => side (F.up some) v false true)
    intro b hb v hv
    exact side_ok (h.up some hb) v hv false true

end Lax512824Proofs.GeoStream
