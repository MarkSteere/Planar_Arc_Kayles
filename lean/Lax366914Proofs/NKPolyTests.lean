import Lax366914Proofs.NKPolyEndpoints

/-! Vertex and edge predicates for the output enumeration of Proposition 2.
All tests scan the full source domain. Their correctness requires no promise
on the input graph beyond its encoding. -/

namespace Lax366914Proofs.OneExit

open Lax366914.Geography Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open Lax366914Proofs.NKPoly

variable {I : Type}

def liveCode (i : I) (n : Number I) (x : LabelCode I) : Test I :=
  match x.tag with
  | 0 => .constant true
  | 1 | 2 => forkCode i n
  | 3 => (reachCode i n x.j).and (splitCode i n x.j).not
  | _ => (retainedCode i n x.j x.k).and (splitCode i n x.k)

theorem liveCode_correct (i : I) (n : Number I) (x : LabelCode I) (a : I → Word)
    (G : Input) (u : Label G) (hw : a i = word G) (hn : n.value a = G.n)
    (hx : Represents a G x u) :
    (liveCode i n x).value a = true ↔ live G u := by
  unfold liveCode
  cases u with
  | start =>
    rw [show x.tag = 0 from hx]
    exact iff_of_true rfl trivial
  | x =>
    rw [show x.tag = 1 from hx]
    exact forkCode_correct i n a G hw hn
  | y =>
    rw [show x.tag = 2 from hx]
    exact forkCode_correct i n a G hw hn
  | old v =>
    obtain ⟨ht,hj⟩ := hx
    rw [ht]
    have hs := splitCode_correct i n x.j a G v hw hn hj
    have hns : (splitCode i n x.j).not.value a = true ↔ ¬splitSink G v := by
      rw [← hs]
      simp [Test.not]
    simp only [live, Test.and, Bool.and_eq_true, hns, reachCode_correct i n x.j a G v hw hn hj]
  | leaf u v =>
    obtain ⟨ht,hj,hk⟩ := hx
    rw [ht]
    simp only [live, Test.and, Bool.and_eq_true,
      retainedCode_correct i n x.j x.k a G u v hw hn hj hk,
      splitCode_correct i n x.k a G v hw hn hk]

private def arcFrom (i : I) (n j : Number I) (x y : LabelCode I) : Test I :=
  Test.exists n (arcMatch (some i) (n.rename some) (j.rename some) (.length none)
    (x.lift some) (y.lift some))

private def oldArc (i : I) (n : Number I) (x y : LabelCode I) : Test I :=
  Test.exists n (arcFrom (some i) (n.rename some) (.length none) (x.lift some) (y.lift some))

private theorem arcFrom_correct (i : I) (n j : Number I) (x y : LabelCode I) (a : I → Word)
    (G : Input) (s t : Label G) (u : Fin G.n)
    (hw : a i = word G) (hn : n.value a = G.n) (hx : Represents a G x s)
    (hy : Represents a G y t) (hj : j.value a = u.val) :
    (arcFrom i n j x y).value a = true ↔
      ∃ v, retained G u v ∧ s = src G u v ∧ t = dest G u v := by
  unfold arcFrom
  apply Marks.exists_iff n _ a _ hn
  intro v
  let z := extend a (List.replicate v.val true)
  exact arcMatch_correct (some i) (n.rename some) (j.rename some) (.length none)
    (x.lift some) (y.lift some) z G s t u v hw hn (hx.lift some (fun _ => rfl))
    (hy.lift some (fun _ => rfl)) hj List.length_replicate

private theorem oldArc_correct (i : I) (n : Number I) (x y : LabelCode I) (a : I → Word)
    (G : Input) (s t : Label G) (hw : a i = word G) (hn : n.value a = G.n)
    (hx : Represents a G x s) (hy : Represents a G y t) :
    (oldArc i n x y).value a = true ↔
      ∃ u v, retained G u v ∧ s = src G u v ∧ t = dest G u v := by
  unfold oldArc
  apply Marks.exists_iff n _ a _ hn
  intro u
  let z := extend a (List.replicate u.val true)
  exact arcFrom_correct (some i) (n.rename some) (.length none)
    (x.lift some) (y.lift some) z G s t u hw hn (hx.lift some (fun _ => rfl))
    (hy.lift some (fun _ => rfl)) List.length_replicate

def edgeCode (i : I) (n : Number I) (x y : LabelCode I) : Test I :=
  ((hasTag x 0).and (oldStart i n y)).or
    (((forkCode i n).and
      (((oldStart i n x).and (hasTag y 1)).or ((hasTag x 1).and (hasTag y 2)))).or
      (oldArc i n x y))

theorem edgeCode_correct (i : I) (n : Number I) (x y : LabelCode I) (a : I → Word)
    (G : Input) (u v : Label G) (hw : a i = word G) (hn : n.value a = G.n)
    (hx : Represents a G x u) (hy : Represents a G y v) :
    (edgeCode i n x y).value a = true ↔ edge G u v := by
  simp only [edgeCode, edge, Test.and, Bool.and_eq_true, Test.or, Bool.or_eq_true,
    hx.start, hy.oldStart i n hw hn, forkCode_correct i n a G hw hn,
    hx.oldStart i n hw hn, hy.isX, hx.isX, hy.isY, oldArc_correct i n x y a G u v hw hn hx hy]

end Lax366914Proofs.OneExit
