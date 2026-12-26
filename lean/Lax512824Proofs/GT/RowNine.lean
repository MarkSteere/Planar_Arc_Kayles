import Lax512824Proofs.Program
import Lax512824Proofs.GeoRoles.PrinterList

/-! The program uses nine-bit blocks for the nine parts of a box. Relate its
finite table to the order of the parts and the exact list of internal arcs. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles Lax434930Proofs.InclusionAux.TimeHelpers.Streaming

def rowTag : Part → List Nat × Nat
  | .a => ([2],0)
  | .b => ([2],1)
  | .m => ([3],2)
  | .z => ([4],3)
  | .d => ([5,6],4)
  | .g => ([7],5)
  | .h => ([8],6)
  | .p => ([1],7)
  | .q => ([0],8)

theorem rowTag_order : internal.zipIdx = Part.all.map rowTag := by decide

theorem nine_internal (c d : Box) (src : Part) :
    (if c == d then nine (rowTag src).1 else nine []) =
    Part.all.flatMap (fun dst => [c == d && Part.edges.contains (src,dst)]) := by
  cases c == d <;> cases src <;> decide

theorem nine_target (c d : Box) (h : Bool) :
    (if c == d then (if h then nine [0] else nine [1]) else nine []) =
      Part.all.flatMap (fun dst =>
        [Site.box c (if h then .a else .b) == Site.box d dst]) := by
  have eq (x y : Part) : (Site.box c x == Site.box d y) = (c == d && x == y) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [eq]
  cases c == d <;> cases h <;> decide

theorem join_eval_rows {I : Type} (xs : List (Code I)) (a : I → List Bool) :
    (join xs).eval a = xs.flatMap (fun c => c.eval a) := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    change c.eval a ++ (join xs).eval a = _
    rw [ih, List.flatMap_cons]

end Lax512824Proofs.GeoStream
