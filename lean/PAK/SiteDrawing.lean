import PAK.SiteLift

/-! A straight-line drawing for either label. -/
namespace PAK.Geometry.Site
open Data Lax68.StraightLineDrawings
noncomputable section

variable {h : ℕ} (hh : h = 4 ∨ h = 8) {x y z w : SiteV h}
include hh

theorem wire_clear (e : SiteWire h x y) (zx : z ≠ x) (zy : z ≠ y) :
    liftP (raw z) ∉ segment ℝ (liftP (raw x)) (liftP (raw y)) := by
  obtain ⟨k,ek,hx,hy⟩ := covered hh e
  have xz := (raw_inj hh).ne zx.symm
  have yz := (raw_inj hh).ne zy.symm
  by_cases loc : raw z ∈ a::b::coords h k
  · exact point_ok (((local_check hh k).2 _ ek).1 _ loc) xz yz
  rcases z with ⟨⟩|⟨⟩|⟨⟨l,v⟩,hv⟩
  · exact (loc (List.mem_cons_self ..)).elim
  · exact (loc (List.mem_cons_of_mem a (List.mem_cons_self ..))).elim
  have hz := inside hh (k := l) (v := v.val) hv
  intro inter
  rcases lt_trichotomy k l with lt|rfl|gt
  · have sep := bands_apart lt hx hy (.inr (.inr hz)) hz xz
    exact Set.disjoint_left.mp sep inter (left_mem_segment ..)
  · exact loc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (coord hv)))
  · have sep := bands_apart gt (.inr (.inr hz)) hz hx hy xz.symm
    exact Set.disjoint_left.mp sep (left_mem_segment ..) inter

theorem wires_apart (e : SiteWire h x y) (f : SiteWire h z w)
    (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) :
    Disjoint (segment ℝ (liftP (raw x)) (liftP (raw y)))
      (segment ℝ (liftP (raw z)) (liftP (raw w))) := by
  obtain ⟨k,ek,hx,hy⟩ := covered hh e
  obtain ⟨l,fl,hz,hw⟩ := covered hh f
  have ne := (raw_inj hh).ne xz
  rcases lt_trichotomy k l with lt|rfl|gt
  · exact bands_apart lt hx hy hz hw ne
  · exact pair_ok (((local_check hh k).2 _ ek).2 _ fl) ne ((raw_inj hh).ne xw)
      ((raw_inj hh).ne yz) ((raw_inj hh).ne yw)
  · exact (bands_apart gt hz hw hx hy ne.symm).symm

theorem ordinary : SiteDrawn h := by
  let d : StraightLineDrawing (siteGraph h) := {
    point := fun x => liftP (raw x)
    injective := lift_inj.comp (raw_inj hh)
    noVertexOnEdge := by
      intro x y z adj hx hy
      rcases adj.2 with e|e
      · exact wire_clear hh e hx hy
      · rw [segment_symm]
        exact wire_clear hh e hy hx
    disjointEdges := by
      intro x y z w adj adj' dis
      have sep := Set.disjoint_left.mp dis
      have xz : x ≠ z := by intro eq; exact @sep x (by simp) (by simp [eq])
      have xw : x ≠ w := by intro eq; exact @sep x (by simp) (by simp [eq])
      have yz : y ≠ z := by intro eq; exact @sep y (by simp) (by simp [eq])
      have yw : y ≠ w := by intro eq; exact @sep y (by simp) (by simp [eq])
      rcases adj.2 with e|e <;> rcases adj'.2 with f|f
      · exact wires_apart hh e f xz xw yz yw
      · rw [segment_symm ℝ (liftP (raw z))]
        exact wires_apart hh e f xw xz yw yz
      · rw [segment_symm ℝ (liftP (raw x))]
        exact wires_apart hh e f yz yw xz xw
      · rw [segment_symm ℝ (liftP (raw x)),segment_symm ℝ (liftP (raw z))]
        exact wires_apart hh e f yw yz xw xz
  }
  refine ⟨d,?_,?_,?_⟩
  · change liftP a = _
    norm_num [liftP,a]
  · change liftP b = _
    norm_num [liftP,b]
  · rintro (⟨⟩|⟨⟩|⟨⟨k,v⟩,hv⟩) ha hb
    · exact (ha rfl).elim
    · exact (hb rfl).elim
    · exact triangle (inside hh (k := k) (v := v.val) hv)
end
end PAK.Geometry.Site
