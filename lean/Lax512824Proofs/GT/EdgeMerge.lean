import Lax512824Proofs.GT.Common

/-! The parity table is addressed only at a listed variable. The merge
uses the bridge in the odd case and the following station otherwise. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles Lax434930Proofs.InclusionAux.TimeHelpers.Streaming

variable {I : Type} {F : Fields I} {a : I → List Bool} {f : Matrix}

theorem following_ok (h : Fits F a f) (v : Number I) (y : Node I) :
    (following F v y).value a = (node a y == Printer.afterMerge f (v.value a)) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, Printer.afterMerge]
  split <;> rename_i hlt <;> cases y <;>
    simp [following, node, Test.and, Test.lt, Test.not, Test.eq_value, Test.constant,
      Number.length, Number.add, Number.constant, succN, zero, h.2.2.2.1, hlt]

theorem odd_variable (h : Fits F a f) (v : Number I) (hv : v.value a ∈ f.variables) :
    (oddAt F v).value a = (v.value a % 2 == 1) := by
  simp only [Matrix.variables, List.mem_range] at hv
  exact h.2.2.2.2 _ (by omega)

theorem merge_ok (h : Fits F a f) (v : Number I) (y : Node I)
    (hv : v.value a ∈ f.variables) :
    (baseEdge F (.merge v) y).value a =
      Printer.baseEdge f (.merge (v.value a)) (node a y) := by
  have he := odd_variable h v hv
  have hn : ∀ u, (Base.bridge u == Printer.afterMerge f (v.value a)) = false := by
    intro u
    unfold Printer.afterMerge
    split <;> rfl
  rw [Printer.baseEdge]
  cases y <;> simp only [baseEdge, Test.and, Test.not, Test.eq_value,
    following_ok h, he] <;> split <;> rename_i hp
  all_goals simp [hp,node,hn]
  apply Bool.eq_iff_iff.mpr
  simp

end Lax512824Proofs.GeoStream
