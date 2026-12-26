import Lax366914Proofs.OneExitBase
import Lax366914Proofs.NKPolyInput

/-! The unfiltered enumeration uses the five constructors of the intermediate
label type in order. Only the last two constructors have numerical fields. -/

namespace Lax366914Proofs.OneExit

open Lax366914.Geography Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming

structure LabelCode (I : Type) where
  tag : ℕ
  j : Number I
  k : Number I

variable {I J : Type}

def Represents (a : I → Word) (G : Input) (x : LabelCode I) : Label G → Prop
  | .start => x.tag = 0
  | .x => x.tag = 1
  | .y => x.tag = 2
  | .old v => x.tag = 3 ∧ x.j.value a = v.val
  | .leaf u v => x.tag = 4 ∧ x.j.value a = u.val ∧ x.k.value a = v.val

def LabelCode.lift (x : LabelCode I) (f : I → J) : LabelCode J :=
  ⟨x.tag, x.j.rename f, x.k.rename f⟩

theorem Represents.lift {x : LabelCode I} {a : I → Word} {b : J → Word} {G : Input}
    {u : Label G} (hx : Represents a G x u) (f : I → J) (hb : ∀ i, b (f i) = a i) :
    Represents b G (x.lift f) u := by
  have he : b ∘ f = a := funext hb
  cases u <;> simpa only [Represents, LabelCode.lift, Number.rename, he] using hx

end Lax366914Proofs.OneExit
