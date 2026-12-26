import Lax512824Proofs.GT.RowLists
import Lax512824Proofs.GT.RowNine

/-! List forms of the rows for internal box parts and gap midpoints. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles

variable {I : Type} {z : Pads I} {a : I → List Bool} {f : Matrix}

private theorem bit_decide {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (x y : α) :
    (x == y) = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem box_bits (hz : FitsPads z a f) (c : Box) (src : Part) :
    row f (.site (.box c src)) = a z.base ++
      ((Printer.boxes f).flatMap (fun d => if c == d then nine (rowTag src).1 else nine [])) ++
      a z.bends ++ ((Printer.links f).map (fun g => Site.box c src == g.1)) := by
  rw [row_parts, hz.1, hz.2.2.1]
  simp only [boxRoles, List.map_map, Function.comp_def, Printer.edge, nine_internal,
    ← List.map_eq_flatMap]
  simp

private theorem site_eq (s t : Site) :
    (Role.site s == Role.site t) = (t == s) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Role.site.injEq]
  exact eq_comm

private theorem site_map (f : Matrix) (s : Site) :
    midBits f s =
      ((Printer.base f).map fun b => s == Site.base b) ++
      ((Printer.boxes f).flatMap fun b => Part.all.map fun part => s == Site.box b part) ++
      ((Printer.occurrences f false).map fun o => s == Site.bend o) ++
      List.replicate (Printer.links f).length false := by
  rw [midBits, roles_map]
  simp only [boxRoles, List.map_map, Function.comp_def, site_eq]
  simp [bit_decide]

private theorem empty_nines (f : Matrix) :
    ((Printer.boxes f).flatMap fun _ => List.replicate 9 false) =
      List.replicate ((Printer.boxes f).length * 9) false := by
  rw [← zero_boxes]
  rfl

theorem marker_bits (hz : FitsPads z a f) (o : Occ) :
    midBits f (.base (.marker o)) =
      ((Printer.base f).map fun x => Base.marker o == x) ++
      a z.boxes ++ a z.bends ++ a z.mids := by
  rw [site_map, hz.2.1, hz.2.2.1, hz.2.2.2]
  simp [bit_decide, Part.all, ← empty_nines]

theorem turn_bits (hz : FitsPads z a f) (o : Occ) :
    midBits f (.bend o) =
      a z.base ++ a z.boxes ++
      ((Printer.occurrences f false).map fun t => o == t) ++ a z.mids := by
  rw [site_map, hz.1, hz.2.1, hz.2.2.2]
  simp [bit_decide, Part.all, ← empty_nines]

theorem port_bits (hz : FitsPads z a f) (c : Box) (h : Bool) :
    midBits f (.box c (if h then .a else .b)) =
      a z.base ++
      ((Printer.boxes f).flatMap fun d =>
        if c == d then (if h then nine [0] else nine [1]) else nine []) ++
      a z.bends ++ a z.mids := by
  rw [site_map, hz.1, hz.2.2.1, hz.2.2.2]
  simp only [nine_target, ← List.map_eq_flatMap]
  simp [bit_decide]

end Lax512824Proofs.GeoStream
