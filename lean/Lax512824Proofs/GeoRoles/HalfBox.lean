import Lax512824Proofs.GeoRoles.Halves
import Lax512824Proofs.GeoRoles.Boxes

/-! A half on a different row or column misses the whole box.
On the same leg, the two ports are consecutive on the track and
are the only parts attaining the extreme travel coordinates. -/
namespace Lax512824Proofs.GeoRoles.DrawingReview

private theorem travel_apart {r : Order} {o : Occ} {l : Leg} {x y z t : Role}
    (h : travel r o l x < travel r o l z ∧ travel r o l x < travel r o l t ∧
         travel r o l y < travel r o l z ∧ travel r o l y < travel r o l t) :
    Apart r x y z t := by
  cases l <;> cases e : increasing r o
  · exact ⟨-1,0,by simpa [travel, score, e] using h⟩
  · exact ⟨1,0,by simpa [travel, score, e] using h⟩
  · exact ⟨0,-1,by simpa [travel, score, e] using h⟩
  · exact ⟨0,1,by simpa [travel, score, e] using h⟩

private def Bounds (w : Role → Int) (c : Box) (s t : Part) : Prop :=
  ∀ i : Part, (w (xr c s) < w (xr c i) ∨ xr c s = xr c i) ∧
    (w (xr c i) < w (xr c t) ∨ xr c i = xr c t)

private theorem horizontal_bounds (r : Order) (c : Box) :
    Bounds (travel r c.horiz .horizontal) c .a .g := by
  intro i
  cases i <;> simp only [travel, Role.point, Site.point, Part.offset] <;>
    split <;> simp <;> omega

private theorem vertical_bounds (r : Order) (c : Box) :
    Bounds (travel r c.vert .vertical) c .b .h := by
  intro i
  cases i <;> simp only [travel, Role.point, Site.point, Part.offset] <;>
    split <;> simp <;> omega

private theorem join_strict {w : Role → Int} {x a z : Role}
    (hx : w x < w a ∨ x = a) (hz : w a < w z ∨ a = z)
    (hne : x ≠ z) : w x < w z := by
  rcases hx with hx | rfl <;> rcases hz with hz | rfl <;> first | contradiction | omega

private theorem same_leg {f : Matrix} (ord : Ordered f)
    {o : Occ} {l : Leg} {x y : Role} {c : Box} {i j s t : Part}
    (hh : Half f o l x y) (hs : Separate x y (xr c i) (xr c j))
    (hp : (Site.box c s, Site.box c t) ∈ ports f o l)
    (hb : Bounds (travel f.order o l) c s t) : Apart f.order x y (xr c i) (xr c j) := by
  have step : (xr c s, xr c t) ∈ steps (track f o l) :=
    (c3 f o hh.1 l _).mpr (Or.inr ⟨_,hp,rfl⟩)
  rcases steps_order (ord o hh.1 l).2.1 hh.step step (hh.different _ _) with
      ⟨hxy, hy, _⟩ | ⟨_, hx, hxy⟩
  · have hi := join_strict hy (hb i).1 hs.2.2.1
    have hj := join_strict hy (hb j).1 hs.2.2.2
    exact travel_apart ⟨Int.lt_trans hxy hi, Int.lt_trans hxy hj, hi, hj⟩
  · have hi := join_strict (hb i).2 hx (Ne.symm hs.1)
    have hj := join_strict (hb j).2 hx (Ne.symm hs.2.1)
    exact Apart.swap (travel_apart ⟨hi, Int.lt_trans hi hxy, hj, Int.lt_trans hj hxy⟩)

private theorem other_row {f : Matrix} (ord : Ordered f)
    {o : Occ} {x y : Role} {c : Box} {i j : Part}
    (hh : Half f o .horizontal x y) (hc : c ∈ f.diagram.boxes) (ne : o ≠ c.horiz) :
    Apart f.order x y (xr c i) (xr c j) := by
  have hn := a2 f o hh.1 c.horiz ((box_iff f c.vert c.horiz).mp hc).2.1 ne
  simp at hn
  have hi := offsets f.order c i
  have hj := offsets f.order c j
  obtain ⟨hx,hy⟩ := half_ends ord hh
  simp only [onLeg, centre, parabola, Int.ofNat_eq_natCast, Nat.mul_assoc] at hi hj hx hy
  rcases Nat.lt_or_gt_of_ne hn.1.2.1 with h|h
  · have hs := Nat.mul_lt_mul_of_lt_of_lt h h
    refine ⟨0,1,?_⟩
    simp only [score, Int.zero_mul, Int.one_mul, Int.zero_add]
    omega
  · have hs := Nat.mul_lt_mul_of_lt_of_lt h h
    refine Apart.swap ⟨0,1,?_⟩
    simp only [score, Int.zero_mul, Int.one_mul, Int.zero_add]
    omega

private theorem other_column {f : Matrix} (ord : Ordered f)
    {o : Occ} {x y : Role} {c : Box} {i j : Part}
    (hh : Half f o .vertical x y) (hc : c ∈ f.diagram.boxes) (ne : o ≠ c.vert) :
    Apart f.order x y (xr c i) (xr c j) := by
  have hn := a2 f o hh.1 c.vert ((box_iff f c.vert c.horiz).mp hc).1 ne
  simp at hn
  have hi := offsets f.order c i
  have hj := offsets f.order c j
  obtain ⟨hx,hy⟩ := half_ends ord hh
  simp only [onLeg, centre, parabola, Int.ofNat_eq_natCast] at hi hj hx hy
  rcases Nat.lt_or_gt_of_ne hn.2.1.2 with h|h
  · refine ⟨1,0,?_⟩
    simp only [score, Int.zero_mul, Int.one_mul, Int.add_zero]
    omega
  · refine Apart.swap ⟨1,0,?_⟩
    simp only [score, Int.zero_mul, Int.one_mul, Int.add_zero]
    omega

theorem half_box {f : Matrix} (ord : Ordered f) {o : Occ} {l : Leg} {x y : Role}
    {c : Box} {i j : Part} (hh : Half f o l x y) (hc : c ∈ f.diagram.boxes)
    (hs : Separate x y (xr c i) (xr c j)) : Apart f.order x y (xr c i) (xr c j) := by
  cases l with
  | horizontal =>
    by_cases he : o = c.horiz
    · subst o
      exact same_leg ord hh hs ((c2 f _ hh.1 _).1.mpr ⟨c,hc,rfl,rfl⟩)
        (horizontal_bounds f.order c)
    · exact other_row ord hh hc he
  | vertical =>
    by_cases he : o = c.vert
    · subst o
      exact same_leg ord hh hs ((c2 f _ hh.1 _).2.mpr ⟨c,hc,rfl,rfl⟩)
        (vertical_bounds f.order c)
    · exact other_column ord hh hc he

end Lax512824Proofs.GeoRoles.DrawingReview
