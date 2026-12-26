import Lax512824Proofs.GeoRoles.WinInput
import Lax512824Proofs.GeoRoles.SignedTruth
import Lax512824Proofs.GeoRoles.SourceCheck
import Lax512824Proofs.GeoRoles.WinVar

/-! The player who marks the start wins exactly when the signed formula is true.
On malformed input the next player wins by taking the only arc. -/
namespace Lax512824Proofs.GeoRoles.WinnerReview
open Lax512824Proofs.GeoRoles.DrawingReview
open Lax512824.Geography
open Lax783278Proofs.Byskov

private theorem marked (w : List Bool) (g : Diagram) (hg : build w = g)
    (x : Role) (hx : g.roles.head? = some x) :
    Winning (input w) ↔ wins g x [x] := by
  have he : (vertexRoles w (input w).start).val = x := by
    rw [← hg, List.head?_eq_getElem?, List.getElem?_eq_getElem (start_exists w)] at hx
    exact (input_start_role w).trans (Option.some.inj hx)
  refine (interface w).trans ?_
  rw [he,hg]

theorem rejected : ∀ w : List Bool, ¬ signedHeader w →
  w ∉ signedLanguage ∧ Winning (input w) := by
  intro w hn
  constructor
  · rintro ⟨r,F,he,_⟩
    exact hn ((signedHeader_iff w).mpr ⟨r,F,he⟩)
  · have hp : parse w = none := by
      cases h : parse w with
      | none => rfl
      | some f => exact (hn ((parse_domain w).mp (by rw [h]; rfl))).elim
    rw [marked w invalid (by simp [build, hp]) (br .badStart) rfl]
    simp [wins, invalid, Diagram.roles, winAfter, legal, Diagram.arcs, br]

theorem accepted : ∀ (r : Nat) (F : SignedCNF r),
  F.True ↔ ¬ Winning (input (signedWord F)) := by
  intro r F
  obtain ⟨f,hp,hf⟩ := signed_truth r F
  rw [marked _ _ (by simp [build, hp]) _ (first_station f),hf]
  apply not_congr
  exact (m2 f (fun _ => false) 0 (Nat.zero_le _)).symm

theorem winner : ∀ w : List Bool, w ∈ signedLanguage ↔ ¬ Winning (input w) := by
  intro w
  by_cases h : signedHeader w
  · obtain ⟨r,F,rfl⟩ := (signedHeader_iff w).mp h
    exact (signedWord_mem F).trans (accepted r F)
  · obtain ⟨hn,hw⟩ := rejected w h
    exact ⟨fun h => (hn h).elim, fun h => (h hw).elim⟩

end Lax512824Proofs.GeoRoles.WinnerReview
