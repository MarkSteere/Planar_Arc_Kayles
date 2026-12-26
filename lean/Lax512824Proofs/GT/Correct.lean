import Lax512824Proofs.GT.Header
import Lax512824Proofs.GT.Matrix

/-! One and the same closed program works on every input word. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles

theorem target_of_parts (H : HeaderPart) (M : MatrixPart) :
    ∀ w : List Bool, program.eval (fun _ => w) = Printer.word w := by
  intro w
  have h := H w
  unfold Printer.word
  cases e : Lax512824Proofs.GeoRoles.parse w with
  | none =>
    rw [e] at h
    exact h
  | some f =>
    rw [e] at h
    obtain ⟨I,F,a,he,hf⟩ := h
    exact he.trans (M I F a f hf)

theorem correct : ∀ w : List Bool, program.eval (fun _ => w) = Printer.word w :=
  target_of_parts header_part matrix_part

end Lax512824Proofs.GeoStream
