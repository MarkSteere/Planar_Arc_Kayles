import Lax366914Proofs.NKPolyReachMath
import Lax366914Proofs.NKPolyMarks

/-! Reachability after removing arcs into the start. At each bounded round
read the previous round's bits and scan all possible predecessors. -/

namespace Lax366914Proofs.OneExit

open Lax366914.Geography Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open Lax366914Proofs.NKPoly

variable {I : Type}

def stepCode (i : I) (n j k : Number I) : Test I :=
  (arcCode i n j k).and (startCode i n k).not

theorem stepCode_correct (i : I) (n j k : Number I) (a : I → Word)
    (G : Input) (u v : Fin G.n) (hw : a i = word G) (hn : n.value a = G.n)
    (hj : j.value a = u.val) (hk : k.value a = v.val) :
    (stepCode i n j k).value a = true ↔ step G u v := by
  have hnot : (startCode i n k).not.value a = true ↔ v ≠ G.start := by
    rw [Ne, ← startCode_correct i n k a G v hw hn hk]
    simp [Test.not]
  simp only [stepCode, Test.and, Bool.and_eq_true, hnot, step,
    arcCode_correct i n j k a G u v hw hn hj hk]

private def frontier (i m : I) (n j : Number I) : Test I :=
  (Test.input m j).or (Test.exists n ((Test.input (some m) (.length none)).and
    (stepCode (some i) (n.rename some) (.length none) (j.rename some))))

private theorem frontier_correct (i m : I) (n j : Number I) (a : I → Word)
    (G : Input) (r : ℕ) (u : Fin G.n) (hw : a i = word G)
    (hm : a m = Marks.bits G (flood G) r)
    (hn : n.value a = G.n) (hj : j.value a = u.val) :
    (frontier i m n j).value a = true ↔ flood G (r+1) u := by
  rw [frontier, flood]
  simp only [Test.or, Bool.or_eq_true, Marks.input_iff m j a G (flood G) r u hm hj]
  apply or_congr Iff.rfl
  apply Marks.exists_iff n _ a _ hn
  intro v
  let z := extend a (List.replicate v.val true)
  have hv : (Number.length none).value z = v.val := List.length_replicate
  simp only [Test.and, Bool.and_eq_true]
  rw [Marks.input_iff (some m) (.length none) z G (flood G) r v hm hv,
    stepCode_correct (some i) (n.rename some) (.length none) (j.rename some) z G v u hw hn hv hj]

def reachCode (i : I) (n j : Number I) : Test I :=
  Marks.read i n j
    (frontier (some (some i)) (some none) ((n.rename some).rename some) (.length none))

theorem reachCode_correct (i : I) (n j : Number I) (a : I → Word)
    (G : Input) (v : Fin G.n) (hw : a i = word G)
    (hn : n.value a = G.n) (hj : j.value a = v.val) :
    (reachCode i n j).value a = true ↔ reach G v := by
  rw [← flood_iff]
  unfold reachCode
  apply Marks.read_correct _ _ _ _ a G v hw hn hj (flood G) (fun _ => Iff.rfl)
  intro r u
  exact frontier_correct (some (some i)) (some none) ((n.rename some).rename some)
    (.length none) (extend (extend a (Marks.bits G (flood G) r)) (List.replicate u.val true))
    G r u hw rfl hn List.length_replicate

def retainedCode (i : I) (n j k : Number I) : Test I :=
  (reachCode i n j).and (stepCode i n j k)

theorem retainedCode_correct (i : I) (n j k : Number I) (a : I → Word)
    (G : Input) (u v : Fin G.n) (hw : a i = word G) (hn : n.value a = G.n)
    (hj : j.value a = u.val) (hk : k.value a = v.val) :
    (retainedCode i n j k).value a = true ↔ retained G u v := by
  simp only [retainedCode, Test.and, Bool.and_eq_true, retained,
    reachCode_correct i n j a G u hw hn hj,
    stepCode_correct i n j k a G u v hw hn hj hk]

end Lax366914Proofs.OneExit
