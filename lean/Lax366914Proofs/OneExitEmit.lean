import Lax366914Proofs.OneExitSlots
import Lax366914Proofs.NKPolyTests

/-! Serializing the output for Proposition 2.
The same filtered ordering supplies the length, start marker, and both
coordinates of every directed adjacency bit. -/

namespace Lax366914Proofs.OneExit

open Lax366914.Geography Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming NKPoly
open scoped Classical

private noncomputable def kept (G : Input) : List (Label G) :=
  (labels G).filter (fun u => decide (live G u))

private theorem kept_map (G : Input) (f : Label G → Word) :
    (labels G).flatMap (fun u => if live G u then f u else []) = (kept G).flatMap f := by
  unfold kept
  induction labels G with
  | nil => rfl
  | cons u l ih =>
    by_cases hu : live G u <;> simp [hu, ih]

private def liveLoop {I : Type} (i : I)
    (body : ∀ {J : Type}, (I → J) → LabelCode J → Code J) : Code I :=
  labelLoop (sizeCode i) (fun r x =>
    Code.when (liveCode (r i) (sizeCode (r i)) x) (body r x) (.literal []))

private theorem liveLoop_run {I : Type} (i : I)
    (body : ∀ {J : Type}, (I → J) → LabelCode J → Code J)
    (a : I → Word) (G : Input) (f : Label G → Word) (hw : a i = word G)
    (hb : ∀ {J : Type} (r : I → J) (b : J → Word), (∀ j, b (r j) = a j) →
      ∀ s v, Represents b G s v → (body r s).eval b = f v) :
    (liveLoop i body).eval a = (kept G).flatMap f := by
  rw [← kept_map]
  unfold liveLoop
  refine labelLoop_run (sizeCode i) _ a G _ (sizeCode_correct i a G hw) ?_
  intro J r b hr x v hx
  have hw' := (hr i).trans hw
  have hl := liveCode_correct _ _ x b G v hw' (sizeCode_correct _ b G hw') hx
  rw [Code.eval_when]
  simp only [hl, hb r b hr x v hx, Code.eval]

private theorem start_ok {I : Type} {a : I → Word} {G : Input} {x : LabelCode I}
    {v : Label G} (hx : Represents a G x v) :
    decide (x.tag = 0) = decide (v = .start) := by
  cases v <;> simp only [Represents] at hx
  · simp [hx]
  · simp [hx]
  · simp [hx]
  · simp [hx.1]
  · simp [hx.1]

def emit : Code Unit :=
  .append
    (.append
      (.append (liveLoop () (fun _ _ => .literal [true])) (.literal [false]))
      (liveLoop () (fun _ x => .literal [decide (x.tag = 0)])))
    (liveLoop () fun r x =>
      liveLoop (r ()) fun t y =>
        (edgeCode (t (r ())) (sizeCode (t (r ()))) (x.lift t) y).code)

theorem emit_correct (G : Input) (_h : OriginalClass G) :
    ∃ L : List (Label G), L.Nodup ∧ (∀ u, u ∈ L ↔ live G u) ∧
      List.replicate L.length true ++ [false] ++ L.map (fun u => decide (u = .start)) ++
        L.flatMap (fun u => L.map fun v => decide (edge G u v)) =
      emit.eval (fun _ : Unit => word G) := by
  let a : Unit → Word := fun _ => word G
  have hw : a () = word G := rfl
  refine ⟨kept G, (labels_nodup G).filter _, ?_, ?_⟩
  · intro z
    simp [kept, labels_mem]
  symm
  change emit.eval a = _
  rw [emit, Code.eval, Code.eval, Code.eval, Code.eval]
  refine congrArg₂ List.append (congrArg₂ List.append (congrArg (fun p => p ++ [false]) ?_) ?_) ?_
  · rw [← List.map_const', List.map_eq_flatMap]
    exact liveLoop_run () (fun _ _ => .literal [true]) a G (fun _ => [true]) hw
      (fun _ _ _ _ _ _ => rfl)
  · rw [List.map_eq_flatMap]
    refine liveLoop_run () _ a G (fun v => [decide (v = .start)]) hw ?_
    intro J r b hr x v hx
    exact congrArg (fun z => [z]) (start_ok hx)
  · refine liveLoop_run () _ a G (fun v => (kept G).map (fun w => decide (edge G v w))) hw ?_
    intro J r b hr x v hx
    have hw' := (hr ()).trans hw
    rw [List.map_eq_flatMap]
    refine liveLoop_run (r ()) _ b G (fun w => [decide (edge G v w)]) hw' ?_
    intro K t c ht y w hy
    have hw'' := (ht (r ())).trans hw'
    rw [Test.correct]
    apply congrArg (fun z => [z])
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact edgeCode_correct _ _ _ y c G v w hw'' (sizeCode_correct _ c G hw'') (hx.lift t ht) hy

end Lax366914Proofs.OneExit
