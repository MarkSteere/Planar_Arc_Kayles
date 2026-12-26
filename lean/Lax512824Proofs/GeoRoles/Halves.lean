import Lax512824Proofs.GeoRoles.Track
import Lax512824Proofs.GeoRoles.BasePoints
import Lax512824Proofs.GeoRoles.TrackPairs

/-! Local consequences of strict travel order. A point on a leg is
identified inside that track before global injectivity is available. -/
namespace Lax512824Proofs.GeoRoles.DrawingReview

def Ordered (f : Matrix) : Prop :=
  ∀ o ∈ f.occurrences, ∀ l : Leg,
    (∀ x ∈ track f o l, onLeg f.order o l (x.point f.order)) ∧
    (track f o l).Pairwise (fun a b =>
      travel f.order o l a + 4 ≤ travel f.order o l b) ∧
    (∀ p ∈ ports f o l,
      travel f.order o l (.site p.2) = travel f.order o l (.site p.1) + 8)

variable {f : Matrix} {o : Occ} {l : Leg} {x y z : Role}

theorem Half.step (h : Half f o l x y) : (x,y) ∈ steps (track f o l) :=
  (c3 f o h.1 l _).mpr (Or.inl h.2)

theorem Half.mem (h : Half f o l x y) (hz : z = x ∨ z = y) :
    z ∈ track f o l := by
  rcases hz with rfl | rfl
  · exact (steps_mem h.step).1
  · exact (steps_mem h.step).2

theorem Half.different (h : Half f o l x y) (a b : Site) :
    (x,y) ≠ (Role.site a,Role.site b) := by
  obtain ⟨g,_,hg⟩ := h.2
  simp [gapEdges] at hg
  rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

theorem half_ends (ord : Ordered f) (hh : Half f o l x y) :
    onLeg f.order o l (x.point f.order) ∧ onLeg f.order o l (y.point f.order) :=
  ⟨(ord o hh.1 l).1 x (steps_mem hh.step).1, (ord o hh.1 l).1 y (steps_mem hh.step).2⟩

theorem track_limits (f : Matrix) (o : Occ) (l : Leg) :
    Role.site (firstSite f.order o l) ∈ track f o l ∧
    Role.site (lastSite f.order o l) ∈ track f o l := by
  unfold track
  generalize firstSite f.order o l = a
  generalize lastSite f.order o l = b
  induction ports f o l generalizing a with
  | nil => simp [through]
  | cons p ps ih =>
    rcases p with ⟨u,v⟩
    simp [through, (ih v).2]

theorem bend_mem (f : Matrix) (o : Occ) (l : Leg) :
    Role.site (.bend o) ∈ track f o l := by
  have he := track_limits f o l
  unfold firstSite lastSite at he
  split at he <;> simp_all

theorem half_identify (ord : Ordered f) (hh : Half f o l x y)
    (hz : z = x ∨ z = y) {a : Role} (ha : a ∈ track f o l)
    (he : z.point f.order = a.point f.order) : z = a := by
  apply track_inj (w := travel f.order o l) (ord o hh.1 l).2.1 (hh.mem hz) ha
  simp only [travel, he]

theorem half_at_base (ord : Ordered f) {b : Base} (hh : Half f o l x y)
    (hz : z = x ∨ z = y) (hb : b ∈ f.order)
    (hr : f.order.idxOf b = (match l with
      | .horizontal => leftRank f.order o
      | .vertical => rightRank f.order o))
    (he : z.point f.order = parabola (f.order.idxOf b)) : z = br b := by
  refine half_identify ord hh hz ?_ (he.trans (base_point hb).symm)
  have hp := f.pick_mem hh.1
  have hm := f.marker_mem hh.1
  have h := track_limits f o l
  cases l <;> simp only [firstSite, lastSite, firstLeg, increasing,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h <;>
    simp only [leftRank, rightRank] at hr
  · by_cases ht : f.order.idxOf (.pick o) < f.order.idxOf (.marker o)
    · rw [rank_inj hb hp (by omega)]
      simpa only [if_pos ht] using h.1
    · rw [rank_inj hb hm (by omega)]
      simpa only [if_neg ht] using h.2
  · by_cases ht : f.order.idxOf (.pick o) < f.order.idxOf (.marker o)
    · rw [rank_inj hb hm (by omega)]
      simpa [ht] using h.2
    · rw [rank_inj hb hp (by omega)]
      simpa [ht] using h.1

end Lax512824Proofs.GeoRoles.DrawingReview
