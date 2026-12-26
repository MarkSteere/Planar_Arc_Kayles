import Lax366914Proofs.NKPolyInput

/-! A bounded vector update common to directed reachability and coloring. -/

namespace Lax366914Proofs.NKPoly.Marks

open Lax366914.Geography Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open scoped Classical

variable {I : Type}


private def layers (i : I) (n : Number I) (q : Test (Option (Option I))) : Code I :=
  Code.iterateValues n.code n.code
    (Code.loop n (startCode (some i) (n.rename some) (.length none)).code)
    (Code.loop (n.rename some) q.code)

def read (i : I) (n j : Number I) (q : Test (Option (Option I))) : Test I where
  value a := (Test.input none (j.rename some)).value (extend a ((layers i n q).eval a))
  code := .bind (layers i n q) (Test.input none (j.rename some)).code
  correct _ := (Test.input none (j.rename some)).correct _

noncomputable def bits (G : Input) (M : ℕ → Fin G.n → Prop) (r : ℕ) : Word :=
  (List.finRange G.n).map (fun v => decide (M r v))

theorem input_iff (m : I) (j : Number I) (a : I → Word) (G : Input) (M : ℕ → Fin G.n → Prop) (r : ℕ)
    (u : Fin G.n) (hm : a m = bits G M r) (hj : j.value a = u.val) :
    (Test.input m j).value a = true ↔ M r u := by
  change ((a m)[j.value a]?).getD false = true ↔ _
  simp [hm, hj, bits, u.isLt]

theorem exists_iff (n : Number I) (t : Test (Option I)) (a : I → Word)
    (s : ℕ) (hn : n.value a = s) (P : Fin s → Prop)
    (h : ∀ v : Fin s, t.value (extend a (List.replicate v.val true)) = true ↔ P v) :
    (Test.exists n t).value a = true ↔ ∃ v, P v := by
  rw [Test.exists_true, hn]
  constructor
  · rintro ⟨v,hv,ht⟩
    exact ⟨⟨v,hv⟩,(h ⟨v,hv⟩).mp ht⟩
  · rintro ⟨v,hv⟩
    exact ⟨v.val,v.isLt,(h v).mpr hv⟩

private theorem loop_bits (n : Number I) (t : Test (Option I)) (a : I → Word)
    (G : Input) (M : ℕ → Fin G.n → Prop) (r : ℕ) (hn : n.value a = G.n)
    (h : ∀ u : Fin G.n, t.value (extend a (List.replicate u.val true)) = true ↔ M r u) :
    (Code.loop n t.code).eval a = bits G M r := by
  simp only [Code.eval_loop, Test.correct, ← List.map_eq_flatMap, hn, bits]
  apply List.ext_getElem
  · simp
  · intro l hl _
    have hlt : l < G.n := by simpa using hl
    rw [List.getElem_map, List.getElem_range, List.getElem_map]
    apply Bool.eq_iff_iff.mpr
    simpa using h ⟨l,hlt⟩


theorem read_correct (i : I) (n j : Number I) (q : Test (Option (Option I))) (a : I → Word)
    (G : Input) (v : Fin G.n) (hw : a i = word G) (hn : n.value a = G.n)
    (hj : j.value a = v.val) (M : ℕ → Fin G.n → Prop)
    (h₀ : ∀ u, M 0 u ↔ u = G.start)
    (hs : ∀ r (u : Fin G.n),
      q.value (extend (extend a (bits G M r)) (List.replicate u.val true)) = true ↔ M (r+1) u) :
    (read i n j q).value a = true ↔ M G.n v := by
  apply input_iff none (j.rename some) (extend a ((layers i n q).eval a)) G M G.n v _ hj
  change (layers i n q).eval a = bits G M G.n
  let t : Test (Option I) := startCode (some i) (n.rename some) (.length none)
  let step := fun acc => ((Code.loop (n.rename some) q.code).eval (extend a acc)).take G.n
  have init : (Code.loop n t.code).eval a = bits G M 0 := by
    apply loop_bits n t a G M 0 hn
    intro u
    rw [h₀]
    exact startCode_correct (some i) (n.rename some) (.length none)
      (extend a (List.replicate u.val true)) G u hw hn List.length_replicate
  have hstep (r : ℕ) : step (bits G M r) = bits G M (r + 1) := by
    have hbody : (Code.loop (n.rename some) q.code).eval (extend a (bits G M r)) =
        bits G M (r + 1) := by
      apply loop_bits (n.rename some) q (extend a (bits G M r)) G M (r + 1) hn
      exact hs r
    unfold step
    rw [hbody, List.take_of_length_le (by simp [bits])]
  have repeat_step (r : ℕ) : step^[r] (bits G M 0) = bits G M r := by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih, hstep]
  change (Code.iterateValues n.code n.code (Code.loop n t.code)
    (Code.loop (n.rename some) q.code)).eval a = _
  rw [Code.eval_iterateValues, init, Number.correct, hn, List.length_replicate]
  exact repeat_step G.n

end Lax366914Proofs.NKPoly.Marks
