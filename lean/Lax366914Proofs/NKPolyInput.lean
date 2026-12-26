import Lax366914Proofs.GeoMemHeader
import Lax783278Proofs.UnaryCode

/-! Read fields of the frozen directed graph encoding by position. -/

namespace Lax366914Proofs.NKPoly

open Lax366914.Geography Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open Lax783278Proofs Lax783278Proofs.DepthFirst
open scoped Classical

variable {I : Type}

def sizeCode (i : I) : Number I := MachineCode.leadingOnes i

def startCode (i : I) (n j : Number I) : Test I :=
  Test.input i ((n.add (.constant 1)).add j)

def arcCode (i : I) (n j k : Number I) : Test I :=
  Test.input i ((n.add (.constant 1)).add (n.add ((j.mul n).add k)))

theorem sizeCode_correct (i : I) (a : I → Word) (G : Input) (hw : a i = word G) :
    (sizeCode i).value a = G.n := by
  change inputVars (a i) = G.n
  rw [hw, GeoMem.width_word]

theorem startCode_correct (i : I) (n j : Number I) (a : I → Word) (G : Input) (u : Fin G.n)
    (hw : a i = word G) (hn : n.value a = G.n) (hj : j.value a = u.val) :
    (startCode i n j).value a = true ↔ u = G.start := by
  change bit (a i) (n.value a + 1 + j.value a) = true ↔ _
  rw [hw, hn, hj, GeoMem.startBit, decide_eq_true_eq]

theorem arcCode_correct (i : I) (n j k : Number I) (a : I → Word) (G : Input)
    (u v : Fin G.n) (hw : a i = word G) (hn : n.value a = G.n)
    (hj : j.value a = u.val) (hk : k.value a = v.val) :
    (arcCode i n j k).value a = true ↔ G.arc u v := by
  change bit (a i) (n.value a + 1 + (n.value a + (j.value a * n.value a + k.value a))) = true ↔ _
  rw [hw, hn, hj, hk, GeoMem.arcBit, decide_eq_true_eq]

end Lax366914Proofs.NKPoly
