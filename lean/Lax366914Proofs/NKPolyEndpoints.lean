import Lax366914Proofs.NKPolyDegree
import Lax366914Proofs.NKPolyLabels

/-! Match the endpoints of an old arc against a pair of output labels.
Each diverted exit leaves the new vertex y. A split sink replaces its
original endpoint by the copy belonging to this particular incoming arc. -/

namespace Lax366914Proofs.OneExit

open Lax366914.Geography Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open Lax366914Proofs.NKPoly
open scoped Classical

variable {I : Type}

def hasTag (x : LabelCode I) (t : ℕ) : Test I := Test.constant (decide (x.tag = t))

def oldStart (i : I) (n : Number I) (x : LabelCode I) : Test I :=
  (hasTag x 3).and (startCode i n x.j)

private def old (x : LabelCode I) (j : Number I) : Test I :=
  (hasTag x 3).and (Test.eq x.j j)

private def leaf (x : LabelCode I) (j k : Number I) : Test I :=
  (hasTag x 4).and ((Test.eq x.j j).and (Test.eq x.k k))

private def branch (b t f : Test I) : Test I :=
  (b.and t).or (b.not.and f)

private def fromLabel (i : I) (n j k : Number I) (x : LabelCode I) : Test I :=
  branch ((startCode i n j).and (divertCode i n k)) (hasTag x 2) (old x j)

private def toLabel (i : I) (n j k : Number I) (x : LabelCode I) : Test I :=
  branch (splitCode i n k) (leaf x j k) (old x k)

section
variable {G : Input} {a : I → Word} {x : LabelCode I} {s : Label G}

theorem Represents.start (hx : Represents a G x s) :
    (hasTag x 0).value a = true ↔ s = .start := by
  cases s <;> simp only [Represents] at hx <;> simp_all [hasTag, Test.constant]

theorem Represents.isX (hx : Represents a G x s) :
    (hasTag x 1).value a = true ↔ s = .x := by
  cases s <;> simp only [Represents] at hx <;> simp_all [hasTag, Test.constant]

theorem Represents.isY (hx : Represents a G x s) :
    (hasTag x 2).value a = true ↔ s = .y := by
  cases s <;> simp only [Represents] at hx <;> simp_all [hasTag, Test.constant]

theorem Represents.oldStart (hx : Represents a G x s) (i : I) (n : Number I)
    (hw : a i = word G) (hn : n.value a = G.n) :
    (oldStart i n x).value a = true ↔ s = .old G.start := by
  cases s with
  | old u =>
    obtain ⟨htag,hj⟩ := hx
    simp only [OneExit.oldStart, Test.and, Bool.and_eq_true, hasTag, Test.constant, htag,
      decide_eq_true_eq, startCode_correct i n x.j a G u hw hn hj, Label.old.injEq, true_and]
  | _ => simp only [Represents] at hx; simp_all [OneExit.oldStart, Test.and, hasTag, Test.constant]

private theorem Represents.old (hx : Represents a G x s) {j : Number I}
    {u : Fin G.n} (hj : j.value a = u.val) :
    (old x j).value a = true ↔ s = .old u := by
  cases s <;> simp only [Represents] at hx <;>
    simp_all [OneExit.old, Test.and, hasTag, Test.constant, Test.eq_value, Fin.val_inj]

private theorem Represents.leaf (hx : Represents a G x s) {j k : Number I}
    {u v : Fin G.n} (hj : j.value a = u.val) (hk : k.value a = v.val) :
    (leaf x j k).value a = true ↔ s = .leaf u v := by
  cases s <;> simp only [Represents] at hx <;>
    simp_all [OneExit.leaf, Test.and, hasTag, Test.constant, Test.eq_value, Fin.val_inj]

private theorem branch_iff (b t f : Test I) (a : I → Word) :
    (branch b t f).value a = true ↔
      if b.value a = true then t.value a = true else f.value a = true := by
  cases h : b.value a <;> simp [branch, Test.or, Test.and, Test.not, h]

private theorem Represents.fromLabel (hx : Represents a G x s) (i : I) (n j k : Number I)
    (u v : Fin G.n) (hw : a i = word G) (hn : n.value a = G.n)
    (hj : j.value a = u.val) (hk : k.value a = v.val) :
    (fromLabel i n j k x).value a = true ↔ s = src G u v := by
  rw [OneExit.fromLabel, branch_iff, src]
  have h : ((startCode i n j).and (divertCode i n k)).value a = true ↔
      u = G.start ∧ divert G v := by
    simp only [Test.and, Bool.and_eq_true, startCode_correct i n j a G u hw hn hj,
      divertCode_correct i n k a G v hw hn hk]
  by_cases he : u = G.start ∧ divert G v
  · rw [if_pos (h.mpr he), if_pos he]
    exact hx.isY
  · rw [if_neg (mt h.mp he), if_neg he]
    exact hx.old hj

private theorem Represents.toLabel (hx : Represents a G x s) (i : I) (n j k : Number I)
    (u v : Fin G.n) (hw : a i = word G) (hn : n.value a = G.n)
    (hj : j.value a = u.val) (hk : k.value a = v.val) :
    (toLabel i n j k x).value a = true ↔ s = dest G u v := by
  rw [OneExit.toLabel, branch_iff, dest]
  have h := splitCode_correct i n k a G v hw hn hk
  by_cases he : splitSink G v
  · rw [if_pos (h.mpr he), if_pos he]
    exact hx.leaf hj hk
  · rw [if_neg (mt h.mp he), if_neg he]
    exact hx.old hk

end

def arcMatch (i : I) (n j k : Number I) (x y : LabelCode I) : Test I :=
  (retainedCode i n j k).and ((fromLabel i n j k x).and (toLabel i n j k y))

theorem arcMatch_correct (i : I) (n j k : Number I) (x y : LabelCode I) (a : I → Word)
    (G : Input) (s t : Label G) (u v : Fin G.n)
    (hw : a i = word G) (hn : n.value a = G.n) (hx : Represents a G x s)
    (hy : Represents a G y t) (hj : j.value a = u.val) (hk : k.value a = v.val) :
    (arcMatch i n j k x y).value a = true ↔
      retained G u v ∧ s = src G u v ∧ t = dest G u v := by
  simp only [arcMatch, Test.and, Bool.and_eq_true, retainedCode_correct i n j k a G u v hw hn hj hk,
    hx.fromLabel i n j k u v hw hn hj hk, hy.toLabel i n j k u v hw hn hj hk]

end Lax366914Proofs.OneExit
