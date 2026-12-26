import Lax366914Proofs.NKPolyReach
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-! Count the retained entrances of a sink or the exits of the start by
emitting one token per successful test. -/

namespace Lax366914Proofs.OneExit

open Lax366914.Geography Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open Lax366914Proofs.NKPoly
open scoped Classical

variable {I : Type}

private def countTests (n : Number I) (t : Test (Option I)) : Number I :=
  let program := Code.loop n (Code.when t (.literal [true]) (.literal []))
  { value := fun a => (program.eval a).length
    code := .bind program (.length none)
    correct := fun _ => rfl }

private theorem three_iff (n : Number I) (t : Test (Option I)) (a : I → Word)
    (s : ℕ) (hn : n.value a = s) (P : Fin s → Prop) [DecidablePred P]
    (h : ∀ v : Fin s, t.value (extend a (List.replicate v.val true)) = true ↔ P v) :
    (Test.eq (countTests n t) (.constant 3)).value a = true ↔
      (Finset.univ.filter P).card = 3 := by
  rw [Test.eq_value, decide_eq_true_eq]
  change ((Code.loop n (Code.when t (.literal [true]) (.literal []))).eval a).length = 3 ↔ _
  have hr : (List.finRange s).map Fin.val = List.range s := by
    apply List.ext_getElem <;> simp
  rw [Code.eval_loop, hn, ← hr, List.flatMap_map]
  simp only [Code.eval_when, h, Code.eval]
  have eq : ((List.finRange s).filter (fun v => decide (P v))).toFinset =
      Finset.univ.filter P := by ext v; simp
  rw [← eq, List.toFinset_card_of_nodup ((List.nodup_finRange s).filter _)]
  have aux (l : List (Fin s)) :
      (l.flatMap (fun v => if P v then [true] else [])).length =
        (l.filter (fun v => decide (P v))).length := by
    induction l with
    | nil => rfl
    | cons v l ih => by_cases hv : P v <;> simp [hv,ih]
  rw [aux]

def splitCode (i : I) (n j : Number I) : Test I :=
  Test.eq (countTests n
    (retainedCode (some i) (n.rename some) (.length none) (j.rename some))) (.constant 3)

theorem splitCode_correct (i : I) (n j : Number I) (a : I → Word)
    (G : Input) (v : Fin G.n) (hw : a i = word G) (hn : n.value a = G.n)
    (hj : j.value a = v.val) :
    (splitCode i n j).value a = true ↔ splitSink G v := by
  unfold splitCode splitSink pred
  apply three_iff n _ a _ hn
  intro u
  exact retainedCode_correct (some i) (n.rename some) (.length none) (j.rename some)
    (extend a (List.replicate u.val true)) G u v hw hn List.length_replicate hj

private def exitTest (i : I) (n j : Number I) : Test I :=
  Test.exists n ((startCode (some i) (n.rename some) (.length none)).and
    (stepCode (some i) (n.rename some) (.length none) (j.rename some)))

private theorem exitTest_correct (i : I) (n j : Number I) (a : I → Word)
    (G : Input) (v : Fin G.n) (hw : a i = word G) (hn : n.value a = G.n)
    (hj : j.value a = v.val) :
    (exitTest i n j).value a = true ↔ step G G.start v := by
  unfold exitTest
  have h : (∃ u, u = G.start ∧ step G u v) ↔ step G G.start v := by simp
  refine Iff.trans ?_ h
  apply Marks.exists_iff n _ a _ hn
  intro u
  let z := extend a (List.replicate u.val true)
  have hu : (Number.length none).value z = u.val := List.length_replicate
  simp only [Test.and, Bool.and_eq_true]
  rw [startCode_correct (some i) (n.rename some) (.length none) z G u hw hn hu,
    stepCode_correct (some i) (n.rename some) (.length none) (j.rename some) z G u v hw hn hu hj]

def forkCode (i : I) (n : Number I) : Test I :=
  Test.eq (countTests n (exitTest (some i) (n.rename some) (.length none))) (.constant 3)

theorem forkCode_correct (i : I) (n : Number I) (a : I → Word) (G : Input)
    (hw : a i = word G) (hn : n.value a = G.n) :
    (forkCode i n).value a = true ↔ fork G := by
  unfold forkCode fork exits
  apply three_iff n _ a _ hn
  intro u
  exact exitTest_correct (some i) (n.rename some) (.length none)
    (extend a (List.replicate u.val true)) G u hw hn List.length_replicate

def divertCode (i : I) (n j : Number I) : Test I :=
  (forkCode i n).and (Test.exists n
    ((exitTest (some i) (n.rename some) (.length none)).and
      (Test.lt (.length none) (j.rename some))))

theorem divertCode_correct (i : I) (n j : Number I) (a : I → Word)
    (G : Input) (v : Fin G.n) (hw : a i = word G) (hn : n.value a = G.n)
    (hj : j.value a = v.val) :
    (divertCode i n j).value a = true ↔ divert G v := by
  simp only [divertCode, Test.and, Bool.and_eq_true, divert, forkCode_correct i n a G hw hn]
  apply and_congr Iff.rfl
  apply Marks.exists_iff n _ a _ hn
  intro u
  let z := extend a (List.replicate u.val true)
  have hu : (Number.length none).value z = u.val := List.length_replicate
  have hj' : (j.rename some).value z = v.val := hj
  simp only [Bool.and_eq_true]
  rw [exitTest_correct (some i) (n.rename some) (.length none) z G u hw hn hu]
  apply and_congr Iff.rfl
  change decide ((Number.length none).value z < (j.rename some).value z) = true ↔ _
  rw [decide_eq_true_eq, hu, hj']
  rfl

end Lax366914Proofs.OneExit
