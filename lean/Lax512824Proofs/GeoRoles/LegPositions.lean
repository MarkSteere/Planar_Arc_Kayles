import Lax512824Proofs.GeoRoles.LegOrder
import Lax512824Proofs.GeoRoles.Track

/-!
The ranks of the two ends give the limits of travel on one leg.
Each port pair is centered at its own scan rank. Consecutive ranks
are at least sixteen units apart in either coordinate.
-/
namespace Lax512824Proofs.GeoRoles.DrawingReview

def axis (l : Leg) (k : Nat) : Int :=
  match l with
  | .horizontal => (parabola k).1
  | .vertical => (parabola k).2

theorem axis_gap (l : Leg) {i j : Nat} (h : i < j) :
    axis l i + 16 ≤ axis l j := by
  have hi := Nat.mul_le_mul h h
  have he : i * i < j * j := by
    rw [Nat.succ_mul, Nat.mul_succ] at hi
    omega
  cases l <;> simp only [axis, parabola, Nat.mul_assoc, Int.ofNat_eq_natCast] <;> omega

def oriented (r : Order) (o : Occ) (l : Leg) (k : Nat) : Int :=
  if increasing r o then axis l k else -axis l k

theorem oriented_gap {r : Order} {o : Occ} {l : Leg} {i j : Nat}
    (h : precedes (increasing r o) i j) :
    oriented r o l i + 16 ≤ oriented r o l j := by
  unfold precedes at h
  unfold oriented
  split at h <;> rename_i d <;> simp only [d, Bool.false_eq_true, ↓reduceIte] <;>
    have := axis_gap l h <;> omega

theorem limits {r : Order} {o : Occ} (l : Leg) (lt : leftRank r o < rightRank r o) :
    onLeg r o l ((firstSite r o l).point r) ∧
    onLeg r o l ((lastSite r o l).point r) ∧
    travel r o l (.site (firstSite r o l)) + 8 ≤ travel r o l (.site (lastSite r o l)) ∧
    travel r o l (.site (firstSite r o l)) =
      (if increasing r o then axis l (leftRank r o) else -axis l (rightRank r o)) ∧
    travel r o l (.site (lastSite r o l)) =
      (if increasing r o then axis l (rightRank r o) else -axis l (leftRank r o)) := by
  have h := axis_gap l lt
  have pair : (if increasing r o then
      r.idxOf (.pick o) = leftRank r o ∧ r.idxOf (.marker o) = rightRank r o
    else r.idxOf (.pick o) = rightRank r o ∧ r.idxOf (.marker o) = leftRank r o) := by
    simp only [increasing,decide_eq_true_eq,leftRank,rightRank]
    split <;> omega
  cases l <;> cases e : increasing r o <;> simp only [e,Bool.false_eq_true,↓reduceIte] at pair <;>
    simp only [travel, Role.point, Site.point, firstSite, lastSite, firstLeg, e, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, axis, onLeg, pair.1, pair.2] at h ⊢ <;> simp only [true_and, and_true] <;> omega

theorem port_position (f : Matrix) (o : Occ) (ho : o ∈ f.occurrences) (l : Leg)
    (p : Passage) (hp : p ∈ ports f o l) :
    let k := legRank f.order l p
    leftRank f.order o < k ∧ k < rightRank f.order o ∧
    onLeg f.order o l (p.1.point f.order) ∧ onLeg f.order o l (p.2.point f.order) ∧
    travel f.order o l (.site p.1) = oriented f.order o l k - 4 ∧
    travel f.order o l (.site p.2) = oriented f.order o l k + 4 := by
  cases l with
  | horizontal =>
    obtain ⟨⟨v,t⟩, hc, eq, rfl⟩ := (c2 f o ho p).1.mp hp
    change t = o at eq
    subst t
    obtain ⟨_,_,_,hl,hr⟩ := (box_iff f v o).mp hc
    refine ⟨hl,hr,?_⟩
    have lo := axis_gap .horizontal hl
    have hi := axis_gap .horizontal hr
    cases e : increasing f.order o <;>
      simp [legRank,Site.point,Role.point,travel,centre,Part.offset,oriented,axis,onLeg,e] at lo hi ⊢ <;> omega
  | vertical =>
    obtain ⟨⟨t,v⟩, hc, eq, rfl⟩ := (c2 f o ho p).2.mp hp
    change t = o at eq
    subst t
    obtain ⟨_,_,hl,hr,_⟩ := (box_iff f o v).mp hc
    refine ⟨hl,hr,?_⟩
    have lo := axis_gap .vertical hl
    have hi := axis_gap .vertical hr
    cases e : increasing f.order o <;>
      simp [legRank,Site.point,Role.point,travel,centre,Part.offset,oriented,axis,onLeg,e] at lo hi ⊢ <;> omega

end Lax512824Proofs.GeoRoles.DrawingReview
