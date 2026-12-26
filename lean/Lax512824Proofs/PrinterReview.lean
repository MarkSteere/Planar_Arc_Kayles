import Lax512824Proofs.GeoRoles.WithWinner

namespace Lax512824Proofs.PrinterReview
open Lax512824Proofs.GeoRoles
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming

def byRole (g : Diagram) : List Bool :=
  g.roles.map (fun _ => true) ++ [false] ++
  g.roles.map (fun x => g.roles.head? == some x) ++
  g.roles.flatMap fun x => g.roles.map fun y => g.arcs.contains (x,y)

private theorem ordered (w : List Bool) :
    (build w).roles = (List.finRange (build w).roles.length).map
      (fun i => (roleAt w i).val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [roleAt]

private theorem ids (n : Nat) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private theorem first (w : List Bool) (i : Fin (build w).roles.length) :
    (build w).roles.head? = some (roleAt w i).val ↔ i.val = 0 := by
  let j : Fin (build w).roles.length := ⟨0,start_exists w⟩
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (start_exists w), Option.some.injEq]
  change (roleAt w j).val = (roleAt w i).val ↔ i.val = 0
  constructor
  · intro e
    have h := congrArg (number w) (Subtype.ext e : roleAt w j = roleAt w i)
    rw [number_roleAt, number_roleAt] at h
    exact congrArg Fin.val h.symm
  · intro e
    rw [show i = j from Fin.ext e]

/-- The two forms print identical words, including the malformed case. -/
theorem exact_word (w : List Bool) : byRole (build w) = (build w).word := by
  unfold byRole Diagram.word
  simp only [ids, List.flatMap_map, List.map_map, Function.comp_def]
  apply congrArg₂ List.append
  · apply congrArg₂ List.append
    · simp
    · conv => lhs; arg 2; rw [ordered w]
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      apply Bool.eq_iff_iff.mpr
      simpa only [Function.comp_apply, beq_iff_eq] using first w i
  · conv => lhs; arg 2; rw [ordered w]
    rw [List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    conv => lhs; arg 2; rw [ordered w]
    rw [List.map_map]
    apply List.map_congr_left
    intro j _
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, List.contains_iff_mem, ← numbered_iff]
    simp [List.mem_map,List.mem_filter]

/-- Existence of a single bounded program for the role encoding. -/
def Prints : Prop := ∃ c : Code Unit, ∀ w : List Bool,
  c.eval (fun _ => w) = byRole (build w)

theorem time_of_prints (h : Prints) :
    Nonempty (Turing.TM2ComputableInPolyTime id id (fun w => (build w).word)) := by
  obtain ⟨c,hc⟩ := h
  have he : (fun w => c.eval (fun _ => w)) = (fun w => (build w).word) :=
    funext fun w => (hc w).trans (exact_word w)
  rw [← he]
  exact Lax783278Proofs.MachineCode.code_polynomial_time c

theorem suffices_to_print (h : Prints) :
    Lax512824.Hardness.HardOn Lax512824.Geography.OriginalClass
      (fun G => ¬ Lax512824.Geography.Winning G) :=
  with_winner (time_of_prints h)

end Lax512824Proofs.PrinterReview
