import Lax512824Proofs.GT.EndsLists
import Lax512824Proofs.GT.Cross

/-! The scans of the gap sources and targets are separate streams. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
variable {I : Type} {F : Fields I} {a : I → List Bool} {f : Matrix}

/-- Scan one sign class of the crossings on a leg. -/
theorem block_ok (h : Fits F a f) (o : Cell I) (ho : cell a o ∈ f.occurrences)
    (hz back pos t : Bool) :
    Runs (block F o hz back pos) a (endSite t) (blockSites f (cell a o) hz back pos t) := by
  intro k K hk
  let rev := if hz && !pos then !back else back
  unfold block
  unfold blockSites
  dsimp only
  rw [List.flatMap_assoc]
  apply cells_ok h (hz != pos) rev
  intro J r b hr x hx
  have hx' := cells_mem f (hz != pos) rev hx
  have ho' : cell b (o.up r) ∈ f.occurrences := by rw [cell_up o r hr]; exact ho
  have g := h.up r hr
  let y : Pair J := if hz then ⟨x,o.up r⟩ else ⟨o.up r,x⟩
  let sign := oddAt (F.up r) x.col
  have test :
      ((if pos then sign else sign.not).and (cross (F.up r) y.v y.h)).value b =
        blockTest (cell a o) hz pos (cell b x) := by
    have e : sign.value b = Printer.positive (cell b x) := oddAt_ok g _ (col_bound hx')
    cases hz <;> cases pos <;>
      simp only [Test.and, Test.not, y, blockTest, Bool.false_eq_true, ↓reduceIte, e,
        cross_ok g _ _ hx' ho', cross_ok g _ _ ho' hx', cell_up o r hr]
  have port : endSite t b (.port hz y) = portSite t hz (cell a o) (cell b x) := by
    cases hz <;> cases t <;> simp [y, endSite, portSite, Printer.port, pair, cell_up o r hr]
  rw [guard_ok, test]
  split
  · next he =>
    rw [List.flatMap_singleton, ← port]
    apply hk r b hr
    refine List.mem_flatMap.mpr ⟨cell b x, hx, ?_⟩
    rw [if_pos he, List.mem_singleton]
    exact port
  · rfl

theorem visits_ok (h : Fits F a f) (o : Cell I) (ho : cell a o ∈ f.occurrences)
    (hz t : Bool) :
    Runs (visits F o hz (Printer.positive (cell a o))) a (endSite t)
      (visitSites f (cell a o) hz t) := by
  rw [visit_projection]
  intro k K hk
  rw [visits, Code.eval, List.flatMap_append]
  congr 1
  · apply block_ok h o ho
    intro J r b hr x hx
    exact hk r b hr x (List.mem_append_left _ hx)
  · apply block_ok h o ho
    intro J r b hr x hx
    exact hk r b hr x (List.mem_append_right _ hx)

theorem bothLegs_ok (h : Fits F a f) (o : Cell I) (ho : cell a o ∈ f.occurrences)
    (t : Bool) :
    Runs (bothLegs F o (Printer.positive (cell a o)) t) a (endSite t)
      (endList f (cell a o) (Printer.positive (cell a o)) t) := by
  intro k K hk
  let back := Printer.positive (cell a o)
  have first := visits_ok h o ho (!back) t k K (by
    intro J r b hr x hx
    apply hk _ _ hr
    cases t <;> simp [endList, back] at hx ⊢ <;> simp [hx])
  have second := visits_ok h o ho back t k K (by
    intro J r b hr x hx
    apply hk _ _ hr
    cases t <;> simp [endList, back] at hx ⊢ <;> simp [hx])
  unfold back at first second
  have lit := hk id a (fun _ => rfl) (.literal o) (by cases t <;> simp [endSite, endList])
  have bend := hk id a (fun _ => rfl) (.bend o) (by cases t <;> simp [endSite, endList])
  cases t <;> simp only [bothLegs, endList, Bool.false_eq_true, ↓reduceIte, join_cons, join_nil,
    lit, bend, first, second, endSite, List.flatMap_append, List.flatMap_singleton,
    List.append_nil, List.append_assoc]

theorem ends_ok (h : Fits F a f) (t : Bool) :
    Runs (ends F t) a (endSite t)
      ((Printer.links f).map (fun g => if t then g.2 else g.1)) := by
  rw [link_projection]
  intro k K hk
  rw [ends, List.flatMap_assoc]
  apply cells_ok h false false
  intro J r b hr o ho
  have ho' := cells_mem f false false ho
  have bck : (oddAt (F.up r) o.col).value b = Printer.positive (cell b o) :=
    oddAt_ok (h.up r hr) _ (col_bound ho')
  rw [Code.eval_when, bck]
  have he := bothLegs_ok (h.up r hr) o ho' t (fun s e => k (s ∘ r) e) K (by
    intro L s c hs x hx
    apply hk _ _ (fun i => (hs (r i)).trans (hr i))
    exact List.mem_flatMap.mpr ⟨cell b o, ho, hx⟩)
  cases e : Printer.positive (cell b o) <;> rw [e] at he <;> exact he

end Lax512824Proofs.GeoStream
