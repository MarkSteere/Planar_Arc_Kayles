import Lax512824Proofs.GT.Counters
import Lax512824Proofs.GT.EdgeFields
import Lax512824Proofs.GT.EdgeMerge

/-! The symbolic adjacency predicates on base roles evaluate to the
tests of the list specification. Only fork and merge need a bound on the variable index. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles Lax434930Proofs.InclusionAux.TimeHelpers.Streaming

variable {I : Type} {F : Fields I} {a : I → List Bool} {f : Matrix}

private theorem eqN (b : I → List Bool) (x y : Number I) :
    (Test.eq x y).value b = (x.value b == y.value b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Test.eq_value]

theorem firstSquare_ok (h : Fits F a f) (v : Number I) (p : Bool) (y : Node I) :
    (firstSquare F v p y).value a =
      Printer.firstSquare f (v.value a) p (node a y) := by
  cases y <;> try rfl
  case spare u q =>
    cases p <;> cases q <;>
      simp [firstSquare, Printer.firstSquare, node, Test.constant, eqN]
  case marker o =>
    simp only [firstSquare, node, Printer.firstSquare, Test.and, Test.not,
      eqN, column_ok, earlierRow_ok h, cell]

theorem fork_ok (h : Fits F a f) (v : Number I) (y : Node I)
    (hv : v.value a ∈ f.variables) :
    (baseEdge F (.fork v) y).value a =
      Printer.baseEdge f (.fork (v.value a)) (node a y) := by
  have even : (!(oddAt F v).value a) = (v.value a % 2 == 0) := by
    rw [odd_variable h v hv]
    apply Bool.eq_iff_iff.mpr
    simp
  cases y <;> simp only [baseEdge, Printer.baseEdge, node, Test.and,
    Test.not, Test.or, even, firstSquare_ok h, eqN]

private theorem marker_ok (h : Fits F a f) (o : Cell I) (y : Node I) :
    (baseEdge F (.marker o) y).value a =
      Printer.baseEdge f (.marker (cell a o)) (node a y) := by
  cases y <;> try rfl
  case between t =>
    simp only [node, baseEdge, Printer.baseEdge, Test.and, Test.not,
      eqN, rowBetween_ok h, Test.lt, cell]
  case merge v =>
    simp only [node, baseEdge, Printer.baseEdge, Test.and, Test.not,
      Test.or, eqN, laterRow_ok h, twice, succN, Number.add, Number.constant, two_mul, cell]
    rfl

theorem baseEdge_ok (h : Fits F a f) (x y : Node I)
    (hx : node a x ∈ Printer.base f) (_hy : node a y ∈ Printer.base f) :
    (baseEdge F x y).value a = Printer.baseEdge f (node a x) (node a y) := by
  rw [PrinterProof.base_eq] at hx
  have hv := PrinterProof.branch_info hx
  cases x with
  | fork v => exact fork_ok h v y hv
  | merge v => exact merge_ok h v y hv
  | marker o => exact marker_ok h o y
  | lead v p => exact firstSquare_ok h v p y
  | bridge v => exact following_ok h v y
  | spare v p =>
    cases y <;> try rfl
    exact eqN a _ _
  | between t =>
    cases y <;> try rfl
    exact same_ok a _ _
  | clause j =>
    cases y <;> try rfl
    all_goals simp only [node, baseEdge, Printer.baseEdge, Test.and, Test.not,
      earlierCol_ok h, eqN, cell]
  | skipClause j =>
    cases y <;> try rfl
    exact eqN a _ _
  | pick o =>
    cases y <;> try rfl
    simp only [node, baseEdge, Printer.baseEdge, Test.and, Test.not,
      eqN, colBetween_ok h, Test.lt, cell]
  | skipLiteral t =>
    cases y <;> try rfl
    exact same_ok a _ _
  | empty => cases y <;> rfl

end Lax512824Proofs.GeoStream
