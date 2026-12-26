import Lax512824Proofs.GT.Common

/-! The four blocks of every row are in the order of the four role lists. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles

theorem roles_map (f : Matrix) (u : Role → Bool) :
    (Printer.roles f).map u =
    ((Printer.base f).map fun b => u (.site (.base b))) ++
    ((Printer.boxes f).flatMap fun b => (boxRoles b).map u) ++
    ((Printer.occurrences f false).map fun o => u (.site (.bend o))) ++
    ((Printer.links f).map fun g => u (.mid g.1 g.2)) := by
  simp only [Printer.roles, boxRoles, ← List.map_eq_flatMap, List.map_append, List.map_map,
    List.map_flatMap, Function.comp_def]

theorem row_parts (f : Matrix) (x : Role) : row f x =
    ((Printer.base f).map fun b => Printer.edge f x (.site (.base b))) ++
    ((Printer.boxes f).flatMap fun b => (boxRoles b).map (Printer.edge f x)) ++
    ((Printer.occurrences f false).map fun o => Printer.edge f x (.site (.bend o))) ++
    ((Printer.links f).map fun g => Printer.edge f x (.mid g.1 g.2)) :=
  roles_map f _

theorem zero_boxes (f : Matrix) :
    ((Printer.boxes f).flatMap fun b => (boxRoles b).map (fun _ => false)) =
      List.replicate ((Printer.boxes f).length * 9) false := by
  induction Printer.boxes f with
  | nil => rfl
  | cons b xs ih =>
    rw [List.flatMap_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm, List.replicate_add]
    rfl

end Lax512824Proofs.GeoStream
