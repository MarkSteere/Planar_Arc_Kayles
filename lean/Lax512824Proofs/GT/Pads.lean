import Lax512824Proofs.GT.Ends
import Lax512824Proofs.GT.Base

/-! A constant output per visited item gives one complete zero block. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles Lax434930Proofs.InclusionAux.TimeHelpers.Streaming

variable {I : Type} {a : I → List Bool}

private theorem zero_output {X : Type → Type 1} {Y : Type} {S : Stream I X}
    {read : ∀ {K : Type}, (K → List Bool) → X K → Y} {xs : List Y}
    (h : Runs S a read xs) (n : Nat) :
    (S fun _ _ => .literal (List.replicate n false)).eval a =
      List.replicate (xs.length * n) false := by
  rw [h _ (fun _ => List.replicate n false) (by intros; rfl)]
  clear h
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm, List.replicate_add]

theorem withPads_ok {F : Fields I} {f : Matrix} (h : Fits F a f)
    (k : ∀ {J : Type}, Fields J → Pads J → Code J) (out : List Bool)
    (hk : ∀ {J : Type} (G : Fields J) (z : Pads J) (b : J → List Bool),
        Fits G b f → FitsPads z b f → (k G z).eval b = out) :
    (withPads F k).eval a = out := by
  simp only [withPads, Code.eval, Code.eval_rename]
  apply hk
  · exact h.up _ (fun _ => rfl)
  · refine ⟨?_,?_,?_,?_⟩
    · have hb := zero_output (base_ok h) 1
      rw [Nat.mul_one] at hb
      exact hb
    · exact zero_output (boxes_ok h) 9
    · have hc := zero_output (cells_ok h false false) 1
      rw [Nat.mul_one] at hc
      exact hc
    · have he := zero_output (ends_ok h false) 1
      rw [List.length_map, Nat.mul_one] at he
      exact he

end Lax512824Proofs.GeoStream
