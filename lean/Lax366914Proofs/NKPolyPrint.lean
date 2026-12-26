import Lax366914Proofs.NKPolyEnum
import Lax366914Proofs.NKPolyOutput
import Lax366914Proofs.NKPolyRep
import Lax366914Proofs.NKPolyInput

/-! Emit the unary header and adjacency matrix by filtering the same ordered
slot enumeration for the header, the rows, and the columns. -/

namespace Lax366914Proofs.NKPoly

open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open Lax434930.PolynomialTime Lax366914.Geography
open scoped Classical

private def selected (D : Domain) (liveT : ∀ {I : Type}, Read I → D.S I → Test I)
    {I : Type} (R : Read I) (body : ∀ {J : Type}, (I → J) → D.S J → Code J) : Code I :=
  D.loop R.n fun r x =>
    Code.when (liveT (R.lift r) x) (body r x) (.literal [])

private theorem filter_flatMap {A : Type} (S : Finset A) (l : List A) (f : A → Word) :
    l.flatMap (fun v => if v ∈ S then f v else []) =
      (l.filter (fun v => decide (v ∈ S))).flatMap f := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    by_cases hv : v ∈ S <;> simp [hv, ih]

private theorem selected_run (D : Domain) (liveT : ∀ {I : Type}, Read I → D.S I → Test I)
    {G : Input} {S : Finset (D.T G)}
    (hl : ∀ {I : Type} (R : Read I) (a : I → Word), Good R a G →
      ∀ x v, D.ok a G x v → ((liveT R x).value a = true ↔ v ∈ S))
    {I : Type} {R : Read I} {a : I → Word} (ha : Good R a G)
    (body : ∀ {J : Type}, (I → J) → D.S J → Code J) (f : D.T G → Word)
    (hb : ∀ {J : Type} (r : I → J) (b : J → Word), (∀ i, b (r i) = a i) →
      ∀ x v, D.ok b G x v → (body r x).eval b = f v) :
    (selected D liveT R body).eval a =
      ((D.vals G).filter (fun v => decide (v ∈ S))).flatMap f := by
  rw [← filter_flatMap]
  unfold selected
  refine D.run R.n _ a G _ ha.size ?_
  intro J r b hr x v hx
  rw [Code.eval_when]
  simp only [hl _ b (ha.lift r hr) x v hx, hb r b hr x v hx, Code.eval]

private def printFrom (D : Domain) (liveT : ∀ {I : Type}, Read I → D.S I → Test I)
    (edgeT : ∀ {I : Type}, Read I → D.S I → D.S I → Test I) {I : Type} (R : Read I) :
    Code I :=
  .append (.append (selected D liveT R (fun _ _ => .literal [true])) (.literal [false]))
    (selected D liveT R (fun r x =>
      selected D liveT (R.lift r) (fun t y =>
        (edgeT ((R.lift r).lift t) (D.ren t x) y).code)))

def printCode (D : Domain) (liveT : ∀ {I : Type}, Read I → D.S I → Test I)
    (edgeT : ∀ {I : Type}, Read I → D.S I → D.S I → Test I) : Code Unit :=
  printFrom D liveT edgeT ⟨(), sizeCode ()⟩

theorem printCode_correct (D : Domain) (liveT : ∀ {I : Type}, Read I → D.S I → Test I)
    (edgeT : ∀ {I : Type}, Read I → D.S I → D.S I → Test I)
    (G : Input) (H : SimpleGraph (D.T G)) [Fintype (D.T G)] (S : Finset (D.T G)) (hG : Valid G)
    (hl : ∀ {I : Type} (R : Read I) (a : I → Word), Good R a G →
      ∀ x v, D.ok a G x v → ((liveT R x).value a = true ↔ v ∈ S))
    (he : ∀ {I : Type} (R : Read I) (a : I → Word), Good R a G →
      ∀ x v y w, D.ok a G x v → D.ok a G y w → ((edgeT R x y).value a = true ↔ H.Adj v w)) :
    ∃ A : Lax783278.Encoding.Graph,
      Lax783278.Encoding.graphWord A = (printCode D liveT edgeT).eval (fun _ : Unit => word G) ∧
      Nonempty ((H.induce (↑S : Set (D.T G))).Iso A.graph) := by
  let R : Read Unit := ⟨(), sizeCode ()⟩
  let a : Unit → Word := fun _ => word G
  let l := (D.vals G).filter (fun v => decide (v ∈ S))
  have ha : Good R a G := ⟨rfl, sizeCode_correct () a G rfl, hG⟩
  have hlv : ∀ v, v ∈ l ↔ v ∈ S := by
    intro v
    simp [l, D.mem]
  obtain ⟨A, hA, iso⟩ := output_graph H l ((D.nodup G).filter _) S hlv
  refine ⟨A, hA.trans ?_, iso⟩
  symm
  change (printFrom D liveT edgeT R).eval a = _
  rw [printFrom, Code.eval, Code.eval, Code.eval]
  refine congrArg₂ List.append (congrArg (fun p => p ++ [false]) ?_) ?_
  · rw [← List.map_const', List.map_eq_flatMap]
    exact selected_run D liveT hl ha (fun _ _ => .literal [true]) (fun _ => [true])
      (fun _ _ _ _ _ _ => rfl)
  · refine selected_run D liveT hl ha _ (fun v => l.map (fun w => decide (H.Adj v w))) ?_
    intro J r b hr x v hx
    rw [List.map_eq_flatMap]
    refine selected_run D liveT hl (ha.lift r hr) _ (fun w => [decide (H.Adj v w)]) ?_
    intro K t c ht y w hy
    rw [Test.correct]
    apply congrArg (fun z => [z])
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact he _ _ ((ha.lift r hr).lift t ht) _ v y w (D.ren_ok t b c G x v ht hx) hy

end Lax366914Proofs.NKPoly
