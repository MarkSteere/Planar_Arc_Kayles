import Lax366914Proofs.NKPolyMarks
import Lax366914Proofs.NKPolyColorMath

namespace Lax366914Proofs.NKPoly

open Lax366914.Geography Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open scoped Classical
open Marks

variable {I : Type}

private def nearTest (i : I) (n j k : Number I) : Test I :=
  (arcCode i n j k).or (arcCode i n k j)

private def touches (i m : I) (n j : Number I) : Test I :=
  Test.exists n ((nearTest (some i) (n.rename some) (j.rename some) (.length none)).and
    (Test.input (some m) (.length none)))

private def nextMark (i m : I) (n j : Number I) : Test I :=
  (Test.input m j).or (Test.exists n
    ((nearTest (some i) (n.rename some) (j.rename some) (.length none)).and
      (touches (some i) (some m) (n.rename some) (.length none))))

private theorem nearTest_correct (i : I) (n j k : Number I) (a : I → Word)
    (G : Input) (u v : Fin G.n) (hw : a i = word G) (hn : n.value a = G.n)
    (hj : j.value a = u.val) (hk : k.value a = v.val) :
    (nearTest i n j k).value a = true ↔ near G u v := by
  change ((arcCode i n j k).value a || (arcCode i n k j).value a) = true ↔ _
  rw [Bool.or_eq_true, arcCode_correct i n j k a G u v hw hn hj hk,
    arcCode_correct i n k j a G v u hw hn hk hj]
  rfl

private theorem touches_correct (i m : I) (n j : Number I) (a : I → Word)
    (G : Input) (r : ℕ) (u : Fin G.n) (hw : a i = word G) (hm : a m = bits G (mark G) r)
    (hn : n.value a = G.n) (hj : j.value a = u.val) :
    (touches i m n j).value a = true ↔ ∃ v, near G u v ∧ mark G r v := by
  unfold touches
  apply exists_iff n _ a _ hn
  intro v
  let z := extend a (List.replicate v.val true)
  have hv : (Number.length none).value z = v.val := List.length_replicate
  simp only [Test.and, Bool.and_eq_true]
  rw [nearTest_correct (some i) (n.rename some) (j.rename some) (.length none) z G u v hw hn hj hv,
    input_iff (some m) (.length none) z G (mark G) r v hm hv]

private theorem nextMark_correct (i m : I) (n j : Number I) (a : I → Word)
    (G : Input) (r : ℕ) (u : Fin G.n) (hw : a i = word G) (hm : a m = bits G (mark G) r)
    (hn : n.value a = G.n) (hj : j.value a = u.val) :
    (nextMark i m n j).value a = true ↔ mark G (r + 1) u := by
  rw [nextMark, mark]
  simp only [Test.or, Bool.or_eq_true, input_iff m j a G (mark G) r u hm hj]
  apply or_congr Iff.rfl
  apply exists_iff n _ a _ hn
  intro v
  let z := extend a (List.replicate v.val true)
  have hv : (Number.length none).value z = v.val := List.length_replicate
  simp only [Test.and, Bool.and_eq_true]
  rw [nearTest_correct (some i) (n.rename some) (j.rename some) (.length none) z G u v hw hn hj hv,
    touches_correct (some i) (some m) (n.rename some) (.length none) z G r v hw hm hn hv]
  simp only [exists_and_left]


def colorCode (i : I) (n j : Number I) : Test I :=
  Marks.read i n j
    (nextMark (some (some i)) (some none) ((n.rename some).rename some) (.length none))

theorem colorCode_correct (i : I) (n j : Number I) (a : I → Word) (G : Input)
    (_hG : Valid G) (v : Fin G.n) (hw : a i = word G)
    (hn : n.value a = G.n) (hj : j.value a = v.val) :
    (colorCode i n j).value a = color G v := by
  apply Bool.eq_iff_iff.mpr
  rw [color, decide_eq_true_eq]
  unfold colorCode
  apply read_correct _ _ _ _ a G v hw hn hj (mark G) (fun _ => Iff.rfl)
  intro r u
  exact nextMark_correct (some (some i)) (some none) ((n.rename some).rename some)
    (.length none) (extend (extend a (bits G (mark G) r)) (List.replicate u.val true))
    G r u hw rfl hn List.length_replicate

end Lax366914Proofs.NKPoly
