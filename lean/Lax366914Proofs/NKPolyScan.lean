import Lax366914Proofs.NKPolyRep
import Lax434930Proofs.InclusionAux.TimeHelpers.BoundedCode

namespace Lax366914Proofs.NKPoly
open Lax366914 Geography Construction
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming Lax434930.PolynomialTime
open scoped Classical

variable {I J : Type} {a : I → Word} {b : J → Word} {G : Input}

variable {R : Read I}

def testFin (R : Read I) (p : Number (Option I) → Test (Option I)) : Test I :=
  Test.exists R.n (p (.length none))

theorem testFin_ok (h : Good R a G) (p : Number (Option I) → Test (Option I)) (P : Fin G.n → Prop)
    (hp : ∀ (u : Fin G.n) (b : Option I → Word) (w : Number (Option I)),
        (∀ i, b (some i) = a i) → w.value b = u.val → ((p w).value b = true ↔ P u)) :
    (testFin R p).value a = true ↔ ∃ u, P u := by
  rw [testFin, Test.exists_true, h.size]
  have eq (u : Fin G.n) :
      (p (.length none)).value (extend a (List.replicate u.val true)) = true ↔ P u :=
    hp u _ _ (fun _ => rfl) (by simp [Number.length, extend])
  exact ⟨fun ⟨j,hj,hp⟩ => ⟨⟨j,hj⟩,(eq ⟨j,hj⟩).mp hp⟩,fun ⟨u,hu⟩ => ⟨u.val,u.isLt,(eq u).mpr hu⟩⟩

theorem rn (x : Number I) (r : I → J) (hb : ∀ i, b (r i) = a i) :
    (x.rename r).value b = x.value a := congrArg x.value (funext hb : b ∘ r = a)

/-- Choose the least-numbered exit, independently of the chosen bipartition. -/
def First (G : Input) (e : Arc G) : Prop :=
  StartArc G e ∧ ∀ x : Fin G.n, G.arc G.start x → e.2.val ≤ x.val

theorem first_exists (h : Valid G) : ∃ e, First G e := by
  let S := Finset.univ.filter fun x => G.arc G.start x
  have hS : S.Nonempty := Finset.card_pos.mp h.2.2.2.2
  have hm := (Finset.mem_filter.mp (S.min'_mem hS)).2
  exact ⟨(G.start,S.min' hS),⟨hm,rfl⟩,fun x hx => Finset.min'_le _ _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ x,hx⟩)⟩

end Lax366914Proofs.NKPoly
