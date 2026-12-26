import PAK.KeyBoardDefs
import Lax366914Proofs.NKPolyRep

namespace PAK.Print
open Lax366914.Geography Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open Lax366914Proofs.NKPoly
open scoped Classical

abbrev K (I : Type) := Number I × Fin 3
abbrev C (I : Type) := K I ⊕ K I ⊕ (K I × Fin 38 × Fin 43)

variable {I : Type}
def ok (a : I → Word) (D : Input) (s : K I) (x : Keys.Key D.n) : Prop :=
  s.1.value a = x.1.val ∧ s.2 = x.2

def rep (a : I → Word) (D : Input) : C I → Keys.Cell D.n → Prop
  | .inl s,.inl x => ok a D s x
  | .inr (.inl s),.inr (.inl x) => ok a D s x
  | .inr (.inr (s,k,v)),.inr (.inr (x,l,w)) => ok a D s x ∧ k = l ∧ v = w
  | _,_ => False

noncomputable def lit (p : Prop) : Test I := .constant (decide p)
theorem lit_ok (p : Prop) (a : I → Word) : (lit p).value a = true ↔ p := decide_eq_true_iff
end PAK.Print
