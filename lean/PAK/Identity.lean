import PAK.Exclusion
import PAK.Lower
import PAK.Subdivide

/-! The value proof uses only the local facts in Rules. They remain to be
verified for the concrete family of trees and regular positions. -/
namespace PAK.Board
open Lax366914 Lax366914Proofs
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical
variable {D : Geography.Input} {V : Type} [DecidableEq V]
  {L : Board D V} {R : Finset V → Prop} {S T : Finset V}

theorem cancels (h : L.Reply R S T) :
    ∃ e ∈ moves L.graph T, L.After R (remove T e.1 e.2) ∧ L.F (remove T e.1 e.2) = L.F S := by
  obtain ⟨e, he, ha, hd⟩ := h
  refine ⟨e, he, ha, Eq.symm (Nat.xor_eq_zero_iff.mp ?_)⟩
  rw [L.delta, hd, Nat.xor_comm (L.g S ^^^ _), Nat.xor_self]

/-- Page 6 proposition under the local obligations of pages 4–8.
The intermediate state between an attack and a reply need not be regular. -/
theorem core_value (r : L.Rules R) (hs : R S) : value L.graph S = L.F S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    have eval (T : Finset V) (ht : L.After R T) (hlt : T.card < S.card) :
        value L.graph T = L.F T := by
      obtain ⟨C, W, hc, sep, rfl⟩ := ht
      have slim : C.card < n := by
        rw [← hn]
        exact lt_of_le_of_lt (Finset.card_le_card Finset.subset_union_left) hlt
      rw [independent L.graph C W sep.1 sep.2.1, L.detach sep, ih _ slim hc rfl]
    rw [recurrence]
    apply SG.mex_eq
    · intro hm
      obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hm
      have lt := smaller L.graph he
      rcases exclusion r hs he with ⟨ha, hn⟩ | reply
      · exact hn ((eval _ ha lt).symm.trans heq)
      · obtain ⟨f, hf, ha, keep⟩ := cancels reply
        exact excludes L.graph hf
          (((eval _ ha (lt_trans (smaller L.graph hf) lt)).trans keep).trans heq.symm)
    · intro t ht
      obtain ⟨e, he, ha, hit⟩ := lower r hs ht
      exact Finset.mem_image.mpr ⟨e, he, (eval _ ha (smaller L.graph he)).trans hit⟩

/-- The initial post pattern and regularity suffice once Rules is discharged. -/
theorem initial (r : L.Rules R) (hs : R S)
    (a : L.A S = Finset.univ.erase D.start) (b : L.B S = Finset.univ) :
    value L.graph S = Geography.value D ∧ (Winning L.graph S ↔ Geography.Winning D) := by
  have sub : L.A S ⊆ L.B S := by rw [b]; exact Finset.subset_univ _
  have e : value L.graph S = Posts.g D (Finset.univ.erase D.start) Finset.univ := by
    rw [core_value r hs, F, r.balanced hs sub, L.charge_zero sub,
        Nat.xor_zero, Nat.xor_zero, g, a, b]
  exact ⟨e.trans (Posts.initial D), by rw [PAK.winning_iff, e, Posts.winning_iff]⟩

open Subdivision in
/-- Compose the checked subdivision and conditional unrestricted-game results.
The input here is the normalized source, preceding all chosen subdivisions. -/
theorem transfer (D : Geography.Input) (es : List (Geography.Edge D.n))
    (hd : Degrees D) (hc : ∃ c, Geography.Bipartition D c) (hn : es.Nodup)
    (he : ∀ e ∈ es, D.arc e.1 e.2 ∧ Geography.indegree D e.2 = 2)
    (L : Board (splitList D es) V) (r : L.Rules R) (hs : R S)
    (a : L.A S = Finset.univ.erase (splitList D es).start) (b : L.B S = Finset.univ) :
    value L.graph S = Geography.value D ∧ (Winning L.graph S ↔ Geography.Winning D) := by
  obtain ⟨_, _, hw, hv, _⟩ := splitList_correct D es hd hc hn he
  obtain ⟨v, w⟩ := initial r hs a b
  exact ⟨v.trans hv, w.trans hw⟩

end PAK.Board
