import Lax512824Proofs.Program

/-! The bounded scans for leading ones, skipping a separator, and computing parities. -/
namespace Lax512824Proofs.GeoStream
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming

private theorem leading_test (w : List Bool) (k : Nat) :
    (∀ j < k+1, w[j]?.getD false = true) ↔ k < (w.takeWhile id).length := by
  induction k generalizing w with
  | zero => cases w with
    | nil => simp
    | cons b w => cases b <;> simp
  | succ k ih =>
    rw [Nat.forall_lt_succ_left]
    cases w with
    | nil => simp
    | cons b w =>
      cases b
      · simp
      · simpa using ih w

variable {I : Type}

theorem eval_leading (i : I) (a : I → List Bool) :
    (leading i).eval a = List.replicate ((a i).takeWhile id).length true := by
  unfold leading guardOut blank
  simp only [Code.eval, Code.eval_when, Test.forall_true, succN, Number.add,
    Number.length, Number.constant, Test.input, extend, Option.elim_none, Option.elim_some,
    List.length_replicate, leading_test]
  rw [selected_prefix, Nat.min_eq_right (List.takeWhile_prefix id).length_le]

theorem eval_after (i n : I) (a : I → List Bool) :
    (after i n).eval a = (a i).drop ((a n).length + 1) := by
  unfold after
  rw [Code.eval, Number.correct, Code.eval]
  simp [extend, succN, Number.add, Number.length, Number.constant]

theorem eval_parities (i : I) (a : I → List Bool) :
    (parities i).eval a = (List.range (a i).length).map (fun c => c % 2 == 1) := by
  unfold parities one
  have eq (n : Nat) : decide (n = 1) = (n == 1) := Bool.eq_iff_iff.mpr (by simp)
  rw [Code.eval, List.map_eq_flatMap]
  simp only [Test.correct, Test.eq_value, Number.mod, Number.length, Number.constant, extend,
    Option.elim_none, List.length_replicate, eq]

end Lax512824Proofs.GeoStream
