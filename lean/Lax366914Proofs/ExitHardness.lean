import Lax366914Proofs.OneExitEmit
import Lax366914Proofs.OneExitTransform
import Lax434930Proofs.PolynomialComposition
import Lax783278Proofs.CodeComputer

namespace Lax366914Proofs.OneExit

open Lax366914 Geography LichtensteinSipser
open Lax434930.PolynomialTime

/--
---
conclusion: Lax366914.SourceProblem.oneExit
---
The forced first arc represents the initial marking in the source game.
For each input word the original reduction supplies a graph in its range,
so the transformation is only needed on the promised graph encodings.
-/
theorem oneExit : HardOn (fun G => Valid G ∧ outdegree G G.start = 1) Winning := by
  intro A hA
  obtain ⟨f,⟨hf⟩,hs⟩ := LichtensteinSipser.hard A hA
  obtain ⟨he⟩ := Lax783278Proofs.MachineCode.code_polynomial_time emit
  refine ⟨_,Lax434930Proofs.PolynomialComposition.comp hf he,?_⟩
  intro w
  obtain ⟨G,hw,hG,hwin⟩ := hs w
  obtain ⟨L,hL,hcov,hcode⟩ := emit_correct G hG
  obtain ⟨H,hh,hv,ho,hm⟩ := transform G hG L hL hcov
  refine ⟨H,?_,⟨hv,ho⟩,hwin.trans hm.symm⟩
  rw [Function.comp_apply, ← hw]
  exact hh.trans hcode

end Lax366914Proofs.OneExit
