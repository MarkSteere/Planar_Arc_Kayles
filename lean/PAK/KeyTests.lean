import PAK.ScanTest
import PAK.PrintDefs
import Lax366914Proofs.NKPolyColor

/-! Interpret the three tags directly in the source word. The same split
test selects both the adjacency convention and the color convention. -/
namespace PAK.Print
open Lax366914.Geography Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open Lax366914Proofs.NKPoly
open scoped Classical
noncomputable section

variable {I : Type} {R : Read I} {a : I → Word} {D : Input}
  {s t : K I} {x y : Keys.Key D.n}

def eqK (s t : K I) : Test I := (Test.eq s.1 t.1).and (lit (s.2 = t.2))

theorem eqK_ok (hx : ok a D s x) (hy : ok a D t y) :
    (eqK s t).value a = true ↔ x = y := by
  rw [eqK,andT,eqT,lit_ok,hx.1,hy.1,hx.2,hy.2,Prod.ext_iff]
  simp only [Fin.ext_iff]

def liveK (R : Read I) (s : K I) : Test I := (lit (s.2 = 0)).or (extraT R s.1)

theorem liveK_ok (h : Good R a D) (hx : ok a D s x) :
    (liveK R s).value a = true ↔ Keys.present D x := by
  rw [liveK,orT,lit_ok,hx.2,extra_ok h hx.1,Keys.present]

def startK (R : Read I) (s : K I) : Test I :=
  (startCode R.i R.n s.1).and (lit (s.2 = 0))

theorem startK_ok (h : Good R a D) (hx : ok a D s x) :
    (startK R s).value a = true ↔ x = Keys.start D := by
  rw [startK,andT,lit_ok,hx.2,startCode_correct _ _ _ _ _ _ h.word h.size hx.1,Prod.ext_iff]
  rfl

private def flipK (R : Read I) (s : K I) : Test I :=
  ((splitT R).and (lit (s.2 = 2))).or ((splitT R).not.and (lit (s.2 = 1)))

def toneK (R : Read I) (s : K I) : Test I :=
  let c := colorCode R.i R.n s.1
  ((flipK R s).and c.not).or ((flipK R s).not.and c)

theorem toneK_ok (h : Good R a D) (hx : ok a D s x) :
    (toneK R s).value a = true ↔ Keys.tone D (color D) x = true := by
  simp only [toneK,flipK,andT,orT,notT,lit_ok,hx.2,split_ok h,
    colorCode_correct _ _ _ _ _ h.valid _ h.word h.size hx.1,Keys.tone]
  cases color D x.1 <;> split <;> simp <;> tauto

def stepT (R : Read I) (s t : K I) : Test I :=
  let i := s.2
  let j := t.2
  let same := Test.eq s.1 t.1
  let pick := pickT R s.1 t.1
  let split := splitT R
  let a := (lit (i = 0)).and ((lit (j = 0)).and ((arcCode R.i R.n s.1 t.1).and pick.not))
  let b := (lit (i = 0)).and ((lit (j = 1)).and (pick.or (split.not.and same)))
  let c := (lit (i = 1)).and ((lit (j = 2)).and same)
  let d := (lit (i = 2)).and (same.and
    ((split.and (lit (j = 0))).or (split.not.and (lit (j = 1)))))
  a.or (b.or (c.or d))

theorem stepT_ok (h : Good R a D) (hx : ok a D s x) (hy : ok a D t y) :
    (stepT R s t).value a = true ↔ Keys.step D x y := by
  simp only [stepT,Keys.step,orT,andT,notT,lit_ok,eqT,split_ok h,pick_ok h hx.1 hy.1,
    arcCode_correct R.i R.n s.1 t.1 a D x.1 y.1 h.word h.size hx.1 hy.1,
    hx.2,hy.2,hx.1,hy.1,Fin.ext_iff]

end
end PAK.Print
