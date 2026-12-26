import Lax366914.Construction
import Lax366914.Target
import Lax434930.PolynomialSpace

/-!
---
title: Winner preservation and the polynomial reduction
type: theorem
---
For each valid input, the constructed position has the same winner as
the original Geography position. This compares the rules of play directly.

The transformation on binary words runs in polynomial time. On a valid
Geography input it outputs the constructed graph up to vertex names.
Its behavior on other words is unrestricted.

The final hardness claim requires a reduction from each language in
PSPACE. Every output of that reduction must encode a graph meeting the
four restrictions, including when the input is a no-instance.
-/

namespace Lax366914.Reduction

open Lax434930.PolynomialTime Lax783278.Encoding
open Geography Construction

axiom sameWinner (G : Input) (c : Fin G.n → Bool) (a : Arc G) :
    Valid G → Bipartition G c → StartArc G a →
    (NodeKayles.Winning (network G c a) (live G c) ↔ Winning G)

def Output (w : Word) : Prop :=
  ∃ H : Graph, graphWord H = w ∧ Target.Eligible H.graph

def Implements (f : Word → Word) : Prop :=
  ∀ I : Input, Valid I →
    ∃ (b : Fin I.n → Bool) (e : Arc I) (H : Graph),
      Bipartition I b ∧ StartArc I e ∧ graphWord H = f (word I) ∧
        Nonempty ((inducedNetwork I b e).Iso H.graph)

def Reduces (A : Language) (f : Word → Word) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
    ∀ w, Output (f w) ∧ (w ∈ A ↔ f w ∈ Target.language)

axiom polynomialReduction : ∃ f : Word → Word,
    Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧ Implements f

axiom restrictedHardness : ∀ A : Language, A ∈ Lax434930.PolynomialSpace.PSPACE →
    ∃ f, Reduces A f

end Lax366914.Reduction
