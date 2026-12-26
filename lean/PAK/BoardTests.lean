import PAK.KeyTests
import PAK.KeyBoardDefs

/-! Tests at a board descriptor. The local tree indices are bounded
constants of the slot enumeration. A single input bit, the transported
color, selects which of the two local rows to consult. -/
namespace PAK.Print
open Lax366914.Geography Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open Lax366914Proofs.NKPoly PAK.Data
open scoped Classical
noncomputable section

variable {I : Type} {R : Read I} {a : I → Word} {D : Input}

private inductive Match (a : I → Word) (D : Input) : C I → Keys.Cell D.n → Prop
  | entry {s x} (p : ok a D s x) : Match a D (.inl s) (.inl x)
  | exit {s x} (p : ok a D s x) : Match a D (.inr (.inl s)) (.inr (.inl x))
  | limb {s x} (p : ok a D s x) (k : Fin 38) (v : Fin 43) :
      Match a D (.inr (.inr (s,k,v))) (.inr (.inr (x,k,v)))

private theorem matching {s : C I} {x : Keys.Cell D.n} (hx : rep a D s x) : Match a D s x := by
  rcases s with s|s|⟨s,k,v⟩ <;> rcases x with x|x|⟨x,l,w⟩ <;> try exact False.elim hx
  · exact .entry hx
  · exact .exit hx
  · obtain ⟨p,rfl,rfl⟩ := hx
    exact .limb p k v

/-- A test with a fixed truth table on the two possible site labels. -/
private def byLabel (R : Read I) (s : K I) (p : ℕ → Prop) : Test I :=
  ((toneK R s).and (lit (p 4))).or ((toneK R s).not.and (lit (p 8)))

private theorem byLabel_ok (h : Good R a D) {s : K I} {x : Keys.Key D.n}
    (hx : ok a D s x) (p : ℕ → Prop) :
    (byLabel R s p).value a = true ↔ p (Keys.label (Keys.tone D (color D) x)) := by
  simp only [byLabel,orT,andT,notT,lit_ok,toneK_ok h hx]
  cases Keys.tone D (color D) x <;> simp [Keys.label]

def liveT (R : Read I) : C I → Test I
  | .inl i => (liveK R i).and (startK R i).not
  | .inr (.inl i) => liveK R i
  | .inr (.inr (i,k,v)) => (liveK R i).and
      (((startK R i).not.or (lit (24 ≤ k.val))).and (byLabel R i fun t => v.val < (copy t k).n))

theorem liveT_ok (h : Good R a D) {s : C I} {x : Keys.Cell D.n} (hx : rep a D s x) :
    (liveT R s).value a = true ↔ Keys.live D (color D) x := by
  cases matching hx with
  | entry p => simp only [liveT,Keys.live,andT,notT,liveK_ok h p,startK_ok h p,ne_eq]
  | exit p => exact liveK_ok h p
  | limb p k v =>
    simp only [liveT,Keys.live,andT,orT,notT,lit_ok,liveK_ok h p,startK_ok h p,byLabel_ok h p,ne_eq]

private def sameCell : C I → C I → Test I
  | .inl i, .inl j => eqK i j
  | .inr (.inl i), .inr (.inl j) => eqK i j
  | .inr (.inr (i,k,u)), .inr (.inr (j,l,v)) => (eqK i j).and (lit (k = l ∧ u = v))
  | _,_ => lit False

private theorem sameCell_ok {s t : C I} {x y : Keys.Cell D.n}
    (hx : rep a D s x) (hy : rep a D t y) :
    (sameCell s t).value a = true ↔ x = y := by
  cases matching hx <;> cases matching hy <;>
    simp only [sameCell, lit_ok, andT, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq]
  · exact eqK_ok (by assumption) (by assumption)
  · exact eqK_ok (by assumption) (by assumption)
  · apply and_congr_left
    intro _
    exact eqK_ok (by assumption) (by assumption)

private def wireT (R : Read I) : C I → C I → Test I
  | .inr (.inl i), .inl j => stepT R i j
  | .inl i, .inr (.inr (j,k,v)) =>
      (eqK i j).and (byLabel R i fun t => k.val < 32 ∧ v.val = (copy t k).x)
  | .inr (.inl i), .inr (.inr (j,k,v)) =>
      (eqK i j).and (byLabel R i fun t =>
        (24 ≤ k.val ∧ k.val < 32 ∧ some v.val ∈ (copy t k).ys) ∨
        (32 ≤ k.val ∧ v.val = (copy t k).x))
  | .inr (.inr (i,k,u)), .inr (.inr (j,l,v)) =>
      (eqK i j).and (byLabel R i fun t => k = l ∧ (copy t k).link u.val v.val)
  | _,_ => lit False

private theorem wireT_ok (h : Good R a D) {s t : C I} {x y : Keys.Cell D.n}
    (hx : rep a D s x) (hy : rep a D t y) :
    (wireT R s t).value a = true ↔ Keys.arc D (color D) x y := by
  cases matching hx <;> cases matching hy <;>
    simp only [wireT, Keys.arc, lit_ok, andT]
  · apply and_congr
    · exact eqK_ok (by assumption) (by assumption)
    · exact byLabel_ok h (by assumption) _
  · exact stepT_ok h (by assumption) (by assumption)
  · apply and_congr
    · exact eqK_ok (by assumption) (by assumption)
    · exact byLabel_ok h (by assumption) _
  · apply and_congr
    · exact eqK_ok (by assumption) (by assumption)
    · exact byLabel_ok h (by assumption) _

def edgeT (R : Read I) (s t : C I) : Test I :=
  (sameCell s t).not.and ((wireT R s t).or (wireT R t s))

theorem edgeT_ok (h : Good R a D) {s t : C I} {x y : Keys.Cell D.n}
    (hx : rep a D s x) (hy : rep a D t y) :
    (edgeT R s t).value a = true ↔ (Keys.graph D (color D)).Adj x y := by
  rw [edgeT,andT,notT,sameCell_ok hx hy,orT,wireT_ok h hx hy,wireT_ok h hy hx]
  rfl

end
end PAK.Print
