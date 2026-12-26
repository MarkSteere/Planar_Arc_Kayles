import Lax512824Proofs.GT.Common
import Lax512824Proofs.GT.HeaderRuns

/-! Correctness of the header, with the matrix evaluator treated as a black box. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles Lax434930Proofs.InclusionAux.TimeHelpers.Streaming

private def HeaderResult (output : List Bool) : Option Matrix → Prop
  | none => output = [true,true,false,true,false,false,true,false,false]
  | some f => ∃ (I : Type) (F : Fields I) (a : I → List Bool),
      output = (matrix F).eval a ∧ Fits F a f

variable {I : Type}

/-- The last test, after the two separators, validates the dimensions.
Bind the variable count and the parity table as the two newest fields. -/
private theorem header_payload (width count bits : I) (a : I → List Bool) :
    HeaderResult ((payload width count bits).eval a)
      (if (a bits).length = (a count).length * (a width).length ∧ (a width).length % 4 = 0
       then some ⟨(a width).length / 4, (a count).length, a bits⟩ else none) := by
  unfold payload
  dsimp only
  rw [Code.eval_when]
  simp only [Test.and, Test.eq_value, Number.length, Number.mul, Number.mod, Number.constant,
    zero, Bool.and_eq_true, decide_eq_true_eq]
  split
  · rename_i h
    rw [Code.eval, Number.correct, Code.eval, eval_parities]
    refine ⟨Option (Option I), ⟨some (some bits),some (some count),some (some width),
      some none,none⟩, _, rfl, ?_⟩
    simp only [Fits, extend, Option.elim_none, Option.elim_some, Number.div, Number.length,
      Number.constant, List.length_replicate]
    refine ⟨True.intro, True.intro, by omega, by omega, ?_⟩
    intro c hc
    rw [List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  · rfl

private theorem header_field2 (width tail : I) (a : I → List Bool) :
    let count := ((a tail).takeWhile id).length
    let bits := (a tail).drop (count + 1)
    HeaderResult ((field2 width tail).eval a)
      (if count < (a tail).length ∧ bits.length = count * (a width).length ∧
          (a width).length % 4 = 0 then some ⟨(a width).length / 4, count, bits⟩ else none) := by
  unfold field2
  dsimp only
  rw [Code.eval, eval_leading, Code.eval_when]
  simp only [Test.lt, Number.length, extend, Option.elim_none, Option.elim_some,
    List.length_replicate, decide_eq_true_eq]
  split
  · rename_i h
    rw [Code.eval, eval_after]
    simp only [h, true_and]
    have hp := header_payload (some (some width)) (some none) none
      (extend (extend a (List.replicate ((a tail).takeWhile id).length true))
        ((a tail).drop (((a tail).takeWhile id).length + 1)))
    simpa only [extend, Option.elim_none, Option.elim_some, List.length_replicate] using hp
  · rename_i h
    rw [if_neg (fun hp => h hp.1)]
    rfl

private theorem header_field1 (i : I) (a : I → List Bool) :
    HeaderResult ((field1 i).eval a) (Lax512824Proofs.GeoRoles.parse (a i)) := by
  unfold field1 Lax512824Proofs.GeoRoles.parse
  dsimp only
  rw [Code.eval, eval_leading, Code.eval_when]
  simp only [Test.lt, Number.length, extend, Option.elim_none, Option.elim_some,
    List.length_replicate, decide_eq_true_eq]
  split
  · rename_i h
    rw [Code.eval, eval_after]
    simp only [h, true_and]
    have hp := header_field2 (some none) none
      (extend (extend a (List.replicate ((a i).takeWhile id).length true))
        ((a i).drop (((a i).takeWhile id).length + 1)))
    simpa only [extend, Option.elim_none, Option.elim_some, List.length_replicate] using hp
  · rename_i h
    rw [if_neg (fun hp => h hp.1)]
    rfl

theorem header_part : HeaderPart := by
  intro w
  have h : HeaderResult (program.eval (fun _ => w)) (Lax512824Proofs.GeoRoles.parse w) :=
    header_field1 () (fun _ => w)
  generalize Lax512824Proofs.GeoRoles.parse w = p at h ⊢
  cases p <;> exact h

end Lax512824Proofs.GeoStream
