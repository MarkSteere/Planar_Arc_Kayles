import Lax512824Proofs.GT.RowLists
import Lax512824Proofs.GT.Edge
import Lax512824Proofs.GT.Ends
import Lax512824Proofs.GT.Base

/-! Base and bend rows. A base vertex can lead to a midpoint only if it
is a literal choice. Every bend compares itself against all gap sources. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
variable {I : Type} {F : Fields I} {z : Pads I} {a : I → List Bool} {f : Matrix}

private theorem literal_test (a : I → List Bool) (o : Cell I) (e : End I) :
    (fromLit o e).value a =
      (Site.base (.pick (cell a o)) == endSite false a e) := by
  apply Bool.eq_iff_iff.mpr
  cases e <;> simp [fromLit, endSite, same_ok, Test.constant]

private theorem bend_test (a : I → List Bool) (o : Cell I) (e : End I) :
    (fromBend o e).value a = (Site.bend (cell a o) == endSite false a e) := by
  apply Bool.eq_iff_iff.mpr
  cases e <;> simp [fromBend, endSite, same_ok, Test.constant]

private theorem nonpick (hz : FitsPads z a f) (x : Base)
    (notPick : ∀ o, x ≠ .pick o) :
    a z.mids = (Printer.links f).map (fun g => Site.base x == g.1) := by
  rw [hz.2.2.2, ← List.map_const]
  apply List.map_congr_left
  intro g hg
  have hs := (links_kind hg).1
  apply Eq.symm
  apply beq_eq_false_iff_ne.mpr
  intro he
  rw [← he] at hs
  cases x <;> try contradiction
  exact notPick _ rfl

private theorem base_bits (hz : FitsPads z a f) (x : Base) :
    row f (.site (.base x)) =
      (Printer.base f).map (Printer.baseEdge f x) ++ a z.boxes ++ a z.bends ++
      (Printer.links f).map (fun g => Site.base x == g.1) := by
  rw [row_parts, hz.2.1, hz.2.2.1, ← zero_boxes]
  simp [boxRoles, Printer.edge, Function.comp_def]

private theorem bend_bits (hz : FitsPads z a f) (o : Occ) :
    row f (.site (.bend o)) =
      a z.base ++ a z.boxes ++ a z.bends ++
      (Printer.links f).map (fun g => Site.bend o == g.1) := by
  rw [row_parts, hz.1, hz.2.1, hz.2.2.1, ← zero_boxes]
  simp [boxRoles, Printer.edge, Function.comp_def]

private theorem base_block (h : Fits F a f) (x : Node I)
    (hx : node a x ∈ Printer.base f) :
    (base F fun r y => one (baseEdge (F.up r) (x.up r) y)).eval a =
      (Printer.base f).map (Printer.baseEdge f (node a x)) := by
  rw [List.map_eq_flatMap]
  apply base_ok h
  intro J r b hr y hy
  rw [one, Test.correct, baseEdge_ok (h.up r hr) _ _ _ hy, node_up _ _ hr]
  rwa [node_up _ _ hr]

theorem baseRow_ok (h : Fits F a f) (hz : FitsPads z a f) (x : Node I)
    (hx : node a x ∈ Printer.base f) :
    (baseRow F z x).eval a = row f (.site (.base (node a x))) := by
  rw [base_bits hz]
  unfold baseRow
  simp only [join_cons, join_nil, Code.eval, List.append_nil, base_block h x hx, List.append_assoc]
  congr 1
  congr 1
  congr 1
  cases x
  case pick o =>
    refine (ends_ok h false _ (fun s => [Site.base (.pick (cell a o)) == s]) ?_).trans ?_
    · intro J r b hr e _
      rw [one, Test.correct, literal_test, cell_up _ _ hr]
    · simp only [← List.map_eq_flatMap, List.map_map, Function.comp_def, node, Bool.false_eq_true,
        ↓reduceIte]
  all_goals exact nonpick hz _ (by simp [node])

theorem bendRow_ok (h : Fits F a f) (hz : FitsPads z a f) (o : Cell I) :
    (bendRow F z o).eval a = row f (.site (.bend (cell a o))) := by
  rw [bend_bits hz]
  unfold bendRow
  simp only [join_cons, join_nil, Code.eval, List.append_nil, List.append_assoc]
  congr 1
  congr 1
  congr 1
  refine (ends_ok h false _ (fun s => [Site.bend (cell a o) == s]) ?_).trans ?_
  · intro J r b hr e _
    rw [one, Test.correct, bend_test, cell_up _ _ hr]
  · simp only [← List.map_eq_flatMap, List.map_map, Function.comp_def, Bool.false_eq_true,
      ↓reduceIte]

end Lax512824Proofs.GeoStream
