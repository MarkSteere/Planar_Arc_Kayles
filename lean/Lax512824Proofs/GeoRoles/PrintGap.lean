import Lax512824Proofs.GeoRoles.PrintGapOrder
import Lax512824Proofs.GeoRoles.PrintVisit
import Lax512824Proofs.GeoRoles.PrintCompare
import Lax512824Proofs.GeoRoles.Track

/-! Turn the sorted port lists into the exact gaps of the two legs. -/
namespace Lax512824Proofs.GeoRoles.PrinterProof
open Printer DrawingReview

theorem leg_eq (f : Matrix) (o : Occ) (ho : o ∈ f.occurrences) (h : Bool) :
    Printer.leg f o h = legGaps f o (if h then .horizontal else .vertical) := by
  let src := if h == forward o then Site.base (.pick o) else Site.bend o
  let dst := if h == forward o then Site.bend o else Site.base (.marker o)
  refine (gap_scan (ahead o h) (port o h) src dst (visitors f o h)
    (visitors_sorted f o ho h) ?_).trans ?_
  · intro t ht u hu
    exact ahead_asymm f ho (visitors_mem f o h ht) (visitors_mem f o h hu) h
  · unfold src dst
    rw [s2 f o ho h, r0 f o ho]
    cases h <;> simp [legGaps, firstSite, lastSite, firstLeg] <;> rfl

theorem links_eq (f : Matrix) : Printer.links f = f.diagram.links := by
  rw [Printer.links, occ_eq]
  change _ = f.occurrences.flatMap (gaps f.order f.diagram.boxes)
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro o ho
  rw [leg_eq f o ho, leg_eq f o ho, c1 f o ho, r0 f o ho]
  cases increasing f.order o <;> rfl

end Lax512824Proofs.GeoRoles.PrinterProof
