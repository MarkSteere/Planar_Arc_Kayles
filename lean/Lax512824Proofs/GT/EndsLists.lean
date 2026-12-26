import Lax512824Proofs.GeoRoles.PrintGap
import Lax512824Proofs.GeoRoles.LinkKinds

/-! Projecting the ordered gaps without searching for their successors. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles Lax512824Proofs.GeoRoles.Printer Lax512824Proofs.GeoRoles.PrinterProof Lax512824Proofs.GeoRoles.DrawingReview

theorem links_kind {f : Matrix} {g : Site × Site} (hg : g ∈ Printer.links f) :
    GapSource g.1 ∧ GapTarget g.2 := by
  rw [links_eq] at hg
  obtain ⟨o, _, he⟩ := List.mem_flatMap.mp hg
  exact gap_kinds _ _ o _ he

/-- The two projections of the gaps around a list of box passages. -/
private theorem step_projection (a : Passage) (xs : List Passage) (b : Site) (target : Bool) :
    ((steps ([a] ++ xs ++ [(b,b)])).map (fun p => (p.1.2,p.2.1))).map
        (fun g => if target then g.2 else g.1) =
      if target then xs.map Prod.fst ++ [b] else a.2 :: xs.map Prod.snd := by
  induction xs generalizing a with
  | nil => cases target <;> rfl
  | cons x xs ih =>
    cases target
    · exact congrArg (List.cons a.2) (ih x)
    · exact congrArg (List.cons x.1) (ih x)

def portSite (target horizontal : Bool) (o x : Occ) : Site :=
  let p := port o horizontal x
  if target then p.1 else p.2

def visitSites (f : Matrix) (o : Occ) (horizontal target : Bool) : List Site :=
  (visitors f o horizontal).map (portSite target horizontal o)

private theorem leg_projection (f : Matrix) (o : Occ) (ho : o ∈ f.occurrences)
    (hz t : Bool) :
    (leg f o hz).map (fun g => if t then g.2 else g.1) =
      if t then visitSites f o hz t ++ [if hz == forward o then Site.bend o else .base (.marker o)]
      else (if hz == forward o then Site.base (.pick o) else .bend o) :: visitSites f o hz t := by
  let l : Leg := if hz then .horizontal else .vertical
  have he : ports f o l = (visitors f o hz).map (port o hz) := by
    rw [s2 f o ho]
    unfold l
    cases hz <;> rfl
  rw [leg_eq f o ho, legGaps]
  rw [step_projection, he]
  simp only [firstSite, lastSite, visitSites, List.map_map, Function.comp_def]
  cases hz <;> cases t <;> cases hh : forward o <;> simp [firstLeg, ← r0 f o ho, hh, portSite]

def endList (f : Matrix) (o : Occ) (back t : Bool) : List Site :=
  let first := visitSites f o (!back) t
  let second := visitSites f o back t
  if t then first ++ [.bend o] ++ second ++ [.base (.marker o)]
  else [.base (.pick o)] ++ first ++ [.bend o] ++ second

theorem positive_not_forward (o : Occ) : positive o = !forward o := by
  unfold positive forward
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
  omega

theorem link_projection (f : Matrix) (t : Bool) :
    (Printer.links f).map (fun g => if t then g.2 else g.1) =
      (occurrences f false).flatMap (fun o => endList f o (positive o) t) := by
  rw [Printer.links, occ_eq, List.map_flatMap]
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro o ho
  rw [List.map_append, leg_projection f o ho, leg_projection f o ho]
  rw [positive_not_forward]
  cases t <;> cases forward o <;> simp [endList]

def blockTest (o : Occ) (hz pos : Bool) (x : Occ) : Bool :=
  (if pos then positive x else !positive x) &&
    (if hz then crossing x o else crossing o x)

def blockSites (f : Matrix) (o : Occ) (hz back pos t : Bool) : List Site :=
  let rev := if hz && !pos then !back else back
  let pool := if hz != pos then byColumn f rev else occurrences f rev
  pool.flatMap fun x => if blockTest o hz pos x then [portSite t hz o x] else []

theorem visit_projection (f : Matrix) (o : Occ) (hz t : Bool) :
    visitSites f o hz t =
      blockSites f o hz (positive o) (!positive o) t ++ blockSites f o hz (positive o) (positive o) t := by
  rw [positive_not_forward o]
  cases hz <;> cases e : forward o <;>
    simp [visitSites, visitors, e, blockSites, blockTest, List.map_flatMap, apply_ite (List.map _)]

end Lax512824Proofs.GeoStream
