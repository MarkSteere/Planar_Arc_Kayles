import Lax512824Proofs.GT.Mark
import Lax512824Proofs.GT.Pads
import Lax512824Proofs.GT.Row
import Lax512824Proofs.GT.SiteRows

/-! Assemble the blocks in role order. The lookup for a midpoint row uses only
the second projection of the gap, even for comparisons with other midpoints. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
variable {I : Type} {F : Fields I} {z : Pads I} {a : I → List Bool} {f : Matrix}

private theorem mid_row (f : Matrix) (x y : Site) :
    row f (.mid x y) = midBits f y := by
  apply List.map_congr_left
  intro v _
  apply Bool.eq_iff_iff.mpr
  cases v <;> simp [Printer.edge]
  exact eq_comm

private theorem rows_in_order (f : Matrix) :
    (Printer.roles f).flatMap (row f) =
      (Printer.base f).flatMap (fun x => row f (.site (.base x))) ++
      (Printer.boxes f).flatMap (fun b => (boxRoles b).flatMap (row f)) ++
      (Printer.occurrences f false).flatMap (fun o => row f (.site (.bend o))) ++
      ((Printer.links f).map (fun g => g.2)).flatMap (midBits f) := by
  simp only [Printer.roles, boxRoles, ← List.map_eq_flatMap, List.flatMap_append,
    List.flatMap_assoc, List.flatMap_map, mid_row]

theorem adjacency_ok (h : Fits F a f) (hz : FitsPads z a f) :
    (adjacency F z).eval a = (Printer.roles f).flatMap (row f) := by
  rw [rows_in_order]
  simp only [adjacency, join_cons, join_nil, List.append_nil, List.append_assoc]
  refine congrArg₂ List.append ?_ (congrArg₂ List.append ?_ (congrArg₂ List.append ?_ ?_))
  · apply base_ok h
    intro J r b hr x hx
    exact baseRow_ok (h.up r hr) (hz.up r hr) x hx
  · apply boxes_ok h
    intro J r b hr x _
    exact boxRows_ok (h.up r hr) (hz.up r hr) x
  · apply cells_ok h false false
    intro J r b hr o _
    exact bendRow_ok (h.up r hr) (hz.up r hr) o
  · apply ends_ok h true
    intro J r b hr x _
    exact midRow_ok (h.up r hr) (hz.up r hr) x

theorem matrix_part : MatrixPart := by
  intro I F a f h
  unfold matrix
  apply withPads_ok h
  intro J G z b hg hz
  rw [Code.eval, header_ok hz, adjacency_ok hg hz]
  simp only [Printer.emit, prefixBits, ← List.map_eq_flatMap]
  rfl

end Lax512824Proofs.GeoStream
