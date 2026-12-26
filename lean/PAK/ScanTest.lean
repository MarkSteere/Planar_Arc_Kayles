import Lax366914Proofs.NKPolyScan
import Lax366914Proofs.NKPolyInput
import PAK.Key

/-! Bounded tests on the original adjacency matrix. A larger incoming
tail witnesses a selected arc. If there are no selected arcs, the least
sink is the unique vertex that receives the two fresh names. -/
namespace PAK.Print
open Lax366914.Geography Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open Lax366914Proofs.NKPoly

variable {I : Type} {R : Read I} {a : I → Word} {D : Input}

private def readEdge (R : Read I) (i j : Number I) : Test I :=
  arcCode R.i R.n i j

private theorem readEdge_ok (h : Good R a D) {i j : Number I} {x y : Fin D.n}
    (hx : i.value a = x.val) (hy : j.value a = y.val) :
    (readEdge R i j).value a = true ↔ D.arc x y :=
  arcCode_correct _ _ _ _ _ _ _ _ h.word h.size hx hy

def pickT (R : Read I) (i j : Number I) : Test I :=
  (readEdge R i j).and (testFin R fun k =>
    (Test.lt (i.rename some) k).and (readEdge (R.lift some) k (j.rename some)))

theorem pick_ok (h : Good R a D) {i j : Number I} {x y : Fin D.n}
    (hx : i.value a = x.val) (hy : j.value a = y.val) :
    (pickT R i j).value a = true ↔ LocalPlan.Pick D x y := by
  rw [pickT, andT, readEdge_ok h hx hy, LocalPlan.Pick]
  apply and_congr Iff.rfl
  apply testFin_ok h _ (fun z => x < z ∧ D.arc z y)
  intro z b k hb hk
  rw [andT,ltT,rn _ _ hb,hx,hk]
  exact and_congr Iff.rfl (readEdge_ok (h.lift some hb) hk ((rn j some hb).trans hy))

def doubleT (R : Read I) (j : Number I) : Test I :=
  testFin R fun i => pickT (R.lift some) i (j.rename some)

theorem double_ok (h : Good R a D) {j : Number I} {y : Fin D.n} (hy : j.value a = y.val) :
    (doubleT R j).value a = true ↔ Keys.double D y := by
  apply testFin_ok h _ (fun x => LocalPlan.Pick D x y)
  intro x b i hb hi
  exact pick_ok (h.lift some hb) hi ((rn j some hb).trans hy)

def splitT (R : Read I) : Test I :=
  testFin R fun j => doubleT (R.lift some) j

theorem split_ok (h : Good R a D) :
    (splitT R).value a = true ↔ Keys.splitting D := by
  apply testFin_ok h _ (Keys.double D)
  intro y b j hb hj
  exact double_ok (h.lift some hb) hj

private def hasExitT (R : Read I) (j : Number I) : Test I :=
  testFin R fun i => readEdge (R.lift some) (j.rename some) i

private theorem hasExit_ok (h : Good R a D) {j : Number I} {y : Fin D.n}
    (hy : j.value a = y.val) :
    (hasExitT R j).value a = true ↔ ∃ x, D.arc y x := by
  apply testFin_ok h _ (D.arc y)
  intro x b i hb hi
  exact readEdge_ok (h.lift some hb) ((rn j some hb).trans hy) hi

private def earlierSinkT (R : Read I) (j : Number I) : Test I :=
  testFin R fun k => (Test.lt k (j.rename some)).and (hasExitT (R.lift some) k).not

private theorem earlierSink_ok (h : Good R a D) {j : Number I} {y : Fin D.n}
    (hy : j.value a = y.val) :
    (earlierSinkT R j).value a = true ↔ ∃ z, z < y ∧ ¬ ∃ x, D.arc z x := by
  apply testFin_ok h _ (fun z => z < y ∧ ¬ ∃ x, D.arc z x)
  intro z b k hb hk
  rw [andT,ltT,rn _ _ hb,hy,hk,notT]
  exact and_congr Iff.rfl (not_congr (hasExit_ok (h.lift some hb) hk))

def sinkT (R : Read I) (j : Number I) : Test I :=
  (hasExitT R j).not.and (earlierSinkT R j).not

theorem sink_ok (h : Good R a D) {j : Number I} {y : Fin D.n}
    (hy : j.value a = y.val) :
    (sinkT R j).value a = true ↔ Keys.sinkAt D y := by
  rw [sinkT,andT,notT,notT,hasExit_ok h hy,earlierSink_ok h hy,Keys.sinkAt]
  apply and_congr Iff.rfl
  constructor
  · intro none k lt
    by_contra empty
    exact none ⟨k,lt,empty⟩
  · rintro smaller ⟨k,lt,empty⟩
    exact empty (smaller k lt)

def extraT (R : Read I) (j : Number I) : Test I :=
  (doubleT R j).or ((splitT R).not.and (sinkT R j))

theorem extra_ok (h : Good R a D) {j : Number I} {y : Fin D.n} (hy : j.value a = y.val) :
    (extraT R j).value a = true ↔ Keys.extra D y := by
  rw [extraT,orT,andT,notT,double_ok h hy,split_ok h,sink_ok h hy,Keys.extra]

end PAK.Print
