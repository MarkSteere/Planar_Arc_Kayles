import PAK.OneFunction
import Lax512824Proofs.GeographyHard
import Lax366914Proofs.ExitHardness
import Lax366914Proofs.GeographyPremise
import Lax783278Proofs.Membership

/-! The proof of the one-exit step is instantiated below with a source
hypothesis. This avoids calling the axiom in the Node Kayles concept file.
The two source conventions are related by the existing transfer theorem. -/
namespace PAK.Completeness
open Lax366914 Geography LichtensteinSipser
open Lax366914Proofs.OneExit

/-- Turn the first move marking the start into a forced first arc. Adapted
from Lax366914Proofs.ExitHardness, with the source premise explicit. -/
theorem oneExitFrom (source : HardOn OriginalClass (fun G => ¬ Winning G)) :
    PAK.Reduction.SourceHard := by
  intro A hA
  obtain ⟨f,⟨hf⟩,hs⟩ := source A hA
  obtain ⟨he⟩ := Lax783278Proofs.MachineCode.code_polynomial_time emit
  refine ⟨_,Lax434930Proofs.PolynomialComposition.comp hf he,?_⟩
  intro w
  obtain ⟨G,hw,hG,hwin⟩ := hs w
  obtain ⟨L,hL,hcov,hcode⟩ := emit_correct G hG
  obtain ⟨H,hh,hv,ho,hm⟩ := transform G hG L hL hcov
  refine ⟨H,?_,⟨hv,ho⟩,hwin.trans hm.symm⟩
  rw [Function.comp_apply, ← hw]
  exact hh.trans hcode

theorem fromGeography
    (h : Lax512824.Hardness.HardOn Lax512824.Geography.OriginalClass
        (fun G => ¬ Lax512824.Geography.Winning G)) :
    PAK.Target.promiseStatement :=
  PAK.Print.promise (oneExitFrom (Lax366914Proofs.GeographyPremise.transfer h))
    Lax783278Proofs.arcKayles_membership

/-- Planar Bipartite Arc Kayles is PSPACE-complete under the promise
convention. The general Arc Kayles algorithm solves promised inputs.
Every reduction output lies in the required class, including outputs
on negative instances. The exact class attains all three bounds. -/
theorem promise : PAK.Target.promiseStatement :=
  fromGeography Lax512824Proofs.geography_hard

theorem bounded : PAK.Target.HardOn PAK.Target.Bounded := promise.2.1

theorem exactClass : PAK.Target.HardOn PAK.Target.Exact := promise.2.2

end PAK.Completeness
