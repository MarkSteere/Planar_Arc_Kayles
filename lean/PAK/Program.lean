import PAK.BoardTests
import PAK.KeyBoard
import Lax366914Proofs.NKPolyPrint
import Lax434930Proofs.PolynomialComposition
import Lax783278Proofs.CodeComputer

/-! A single bounded program for both cases of source preparation.
Its input is the Geography word, its output the header and adjacency
matrix of the actual Arc Kayles board. -/
namespace PAK.Print
open Lax366914.Geography Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open Lax366914Proofs.NKPoly
open scoped Classical
noncomputable section

def keyD := points.prod (finite (Fin 3))
def cells := keyD.sum (keyD.sum (keyD.prod ((finite (Fin 38)).prod (finite (Fin 43)))))

theorem rep_ok {I : Type} {a : I → Word} {D : Input} {s : C I} {x : Keys.Cell D.n}
    (h : cells.ok a D s x) : rep a D s x := by
  rcases s with s|s|⟨s,k,u⟩ <;> rcases x with x|x|⟨x,l,v⟩ <;> exact h

def program : Code Unit :=
  printCode cells (fun R v => liveT R v) (fun R v w => edgeT R v w)

def transform (w : Word) := program.eval (fun _ => w)

theorem time : Nonempty (Turing.TM2ComputableInPolyTime id id transform) :=
  Lax783278Proofs.MachineCode.code_polynomial_time program

theorem output (D : Input) (h : Valid D) : LocalPlan.Prints D (transform (word D)) := by
  let _ : Fintype (cells.T D) := inferInstanceAs (Fintype (Keys.Cell D.n))
  obtain ⟨H,hw,iso⟩ := printCode_correct cells (fun R v => liveT R v)
      (fun R v w => edgeT R v w) D (Keys.graph D (color D))
      (show Finset (Keys.Cell D.n) from Finset.univ.filter (Keys.live D (color D))) h
      (by
        intro I R a hR s x hx
        have hm (v : Keys.Cell D.n) :
            v ∈ Finset.univ.filter (Keys.live D (color D)) ↔ Keys.live D (color D) v :=
          Finset.mem_filter.trans (and_iff_right (Finset.mem_univ v))
        exact (liveT_ok hR (rep_ok hx)).trans (hm x).symm)
      (by
        intro I R a hR s x t y hx hy
        exact edgeT_ok hR (rep_ok hx) (rep_ok hy))
  unfold transform program
  rw [← hw]
  exact Keys.prints_of_filter h (color D) (color_valid D h) H iso

/-- The particular polynomial-time program preserves the whole game value
on every valid input. The start need not have just one exit. -/
theorem exact_output (D : Input) (h : Valid D) :
    ∃ H : Lax783278.Encoding.Graph, Lax783278.Encoding.graphWord H = transform (word D) ∧
      Target.Exact H ∧ Lax783278.Grundy.value H.graph Finset.univ = value D ∧
      (Winning D ↔ Lax783278.ArcKayles.Winning H.graph Finset.univ) :=
  LocalPlan.prints_correct h (output D h)

theorem printer : Reduction.Printer := ⟨transform,time,fun D h _ => output D h⟩

theorem polynomial_reduction : Target.reductionStatement := Reduction.of_printer printer

theorem composition : Reduction.Composition := by
  rintro f g ⟨hf⟩ ⟨hg⟩
  exact Lax434930Proofs.PolynomialComposition.comp hf hg

theorem promise (src : Reduction.SourceHard)
    (mem : Lax783278.Encoding.arcKayles ∈ Lax434930.PolynomialSpace.PSPACE) :
    Target.promiseStatement :=
  Reduction.promise_of_printer src mem composition printer

end
end PAK.Print
