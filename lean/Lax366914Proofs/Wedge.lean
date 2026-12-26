import Lax366914Proofs.DrawingProbe

/-!
Wedge insertions, including the guard used when a second base receives a
fourth ray. The guard is an open set of *positions* in the original drawing.
It can therefore be imposed on a new vertex before the base is split.
-/

namespace Lax366914Proofs.Geo

open DrawingProbe Lax68.StraightLineDrawings

set_option autoImplicit false
variable {V : Type*} {G : SimpleGraph V}

private theorem det_reverse (u v : Point) : cross v u = -cross u v := by
  unfold cross
  ring

private theorem det_scale (t : ℝ) (u v : Point) :
    cross (t • u) v = t * cross u v := by
  change (t * u.1) * v.2 - (t * u.2) * v.1 = t * (u.1 * v.2 - u.2 * v.1)
  ring

private theorem line_scalar {u v : Point} (h : cross u v = 0) (hu : u ≠ 0) :
    ∃ t : ℝ, v = t • u := by
  unfold cross at h
  by_cases h1 : u.1 = 0
  · have h2 : u.2 ≠ 0 := fun he => hu (Prod.ext h1 he)
    refine ⟨v.2 / u.2, Prod.ext ?_ ?_⟩
    · change v.1 = v.2 / u.2 * u.1
      field_simp
      nlinarith
    · change v.2 = v.2 / u.2 * u.2
      exact (div_mul_cancel₀ v.2 h2).symm
  · refine ⟨v.1 / u.1, Prod.ext ?_ ?_⟩
    · change v.1 = v.1 / u.1 * u.1
      exact (div_mul_cancel₀ v.1 h1).symm
    · change v.2 = v.1 / u.1 * u.2
      field_simp
      nlinarith

private theorem neighbor_scale_negative (D : StraightLineDrawing G) {x P Q : V}
    (hP : G.Adj x P) (hQ : G.Adj x Q) (hpq : P ≠ Q) {t : ℝ}
    (he : D.point Q - D.point x = t • (D.point P - D.point x)) :
    t < 0 := by
  by_contra! hn
  rcases le_or_gt t 1 with ht | ht
  · apply D.noVertexOnEdge hP hQ.ne.symm hpq.symm
    rw [segment_eq_image']
    refine ⟨t, ⟨hn,ht⟩, ?_⟩
    dsimp only
    rw [← he]
    simp
  · apply D.noVertexOnEdge hQ hP.ne.symm hpq
    rw [segment_eq_image']
    refine ⟨t⁻¹, ⟨inv_nonneg.mpr hn, inv_le_one_of_one_le₀ ht.le⟩, ?_⟩
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
    dsimp only
    rw [he, inv_smul_smul₀ ht0]
    simp

/-- Distinct neighbors cannot occupy the same positive ray from their base. -/
theorem cross_zero_opposite (D : StraightLineDrawing G) {x P Q : V}
    (hP : G.Adj x P) (hQ : G.Adj x Q) (hpq : P ≠ Q)
    (hc : cross (D.point P - D.point x) (D.point Q - D.point x) = 0) :
    ∃ t : ℝ, t < 0 ∧ D.point Q - D.point x = t • (D.point P - D.point x) := by
  obtain ⟨t,he⟩ := line_scalar hc (sub_ne_zero.mpr (D.injective.ne hP.ne.symm))
  exact ⟨t, neighbor_scale_negative D hP hQ hpq he, he⟩

private theorem third_off_line (D : StraightLineDrawing G) {x P Q Z : V}
    (hP : G.Adj x P) (hQ : G.Adj x Q) (hZ : G.Adj x Z)
    (hpq : P ≠ Q) (hzp : Z ≠ P) (hzq : Z ≠ Q)
    (hc : cross (D.point P - D.point x) (D.point Q - D.point x) = 0) :
    cross (D.point P - D.point x) (D.point Z - D.point x) ≠ 0 := by
  intro h
  obtain ⟨s,hs,hq⟩ := cross_zero_opposite D hP hQ hpq hc
  have hz : cross (D.point Q - D.point x) (D.point Z - D.point x) = 0 := by
    rw [hq, det_scale, h, mul_zero]
  obtain ⟨t,ht,he⟩ := cross_zero_opposite D hQ hZ hzq.symm hz
  rw [hq, smul_smul] at he
  exact (mul_pos_of_neg_of_neg ht hs).not_ge
    (neighbor_scale_negative D hP hZ hzp.symm he).le

/-- A single direction and open region work for later drawings in which
the two selected rays have not moved. The other neighbors of the base
may have changed, provided all of them lie in the region. -/
abbrev WedgeReady (D : StraightLineDrawing G) (x P Q : V) (U : Set Point) (w : Point) : Prop :=
  ∀ (H : SimpleGraph V) (p : V → Point) (y : V),
    p x = D.point x → p P = D.point P → p Q = D.point Q → p y = p x →
    (∀ a, H.Adj x a → a ≠ y → a = P ∨ a = Q ∨ p a ∈ U) →
    (∀ a, H.Adj y a → a ≠ x → a = P ∨ a = Q) →
    SplitDirection H p x y w

private theorem wedge_exchange {D : StraightLineDrawing G} {x P Q : V}
    {U : Set Point} {w : Point} (h : WedgeReady D x P Q U w) :
    WedgeReady D x Q P U w := by
  intro H p y fx fq fp fy hx hy
  apply h H p y fx fp fq fy
  · intro a ha hay
    rcases hx a ha hay with hq | hp | hr
    · exact .inr (.inl hq)
    · exact .inl hp
    · exact .inr (.inr hr)
  · exact fun a ha hax => (hy a ha hax).symm

private def Exterior (o u v : Point) : Set Point :=
  {r | cross u (r - o) < 0 ∨ cross (r - o) v < 0}

private def Interior (o u v : Point) : Set Point :=
  {r | 0 < cross u (r - o) ∧ 0 < cross (r - o) v}

private theorem open_exterior (o u v : Point) : IsOpen (Exterior o u v) := by
  change IsOpen ({r : Point | cross u (r-o) < 0} ∪ {r : Point | cross (r-o) v < 0})
  apply IsOpen.union
  · apply isOpen_lt _ continuous_const
    unfold cross
    fun_prop
  · apply isOpen_lt _ continuous_const
    unfold cross
    fun_prop

private theorem open_interior (o u v : Point) : IsOpen (Interior o u v) := by
  change IsOpen ({r : Point | 0 < cross u (r-o)} ∩ {r : Point | 0 < cross (r-o) v})
  apply IsOpen.inter
  · apply isOpen_lt continuous_const
    unfold cross
    fun_prop
  · apply isOpen_lt continuous_const
    unfold cross
    fun_prop

private theorem boundary_cells {H : SimpleGraph V} {p : V → Point} {x P Q : V}
    {o u v : Point} (hx : p x = o)
    (hp : p P - o = u) (hq : p Q - o = v)
    (hc : 0 ≤ cross u v) {a : V} (ha : DrawingCell H x a)
    (he : H.Adj x a → a = P ∨ a = Q) :
    (cross u (p a - o) ≤ 0 ∨ cross (p a - o) v ≤ 0) ∧
    (0 ≤ cross u (p a - o) ∧ 0 ≤ cross (p a - o) v) := by
  have hu : cross u u = 0 := by unfold cross; ring
  have hv : cross v v = 0 := by unfold cross; ring
  rcases ha with rfl | ha
  · simp [hx, cross]
  rcases he ha with rfl | rfl
  · rw [hp,hu]
    exact ⟨.inl le_rfl,le_rfl,hc⟩
  · rw [hq,hv]
    exact ⟨.inr le_rfl,hc,le_rfl⟩

private theorem direct_wedge (D : StraightLineDrawing G) {x P Q : V}
    {u v w : Point}
    (eu : D.point P - D.point x = u) (ev : D.point Q - D.point x = v)
    (hc : 0 ≤ cross u v) (hu : 0 < cross u w) (hv : 0 < cross w v) :
    WedgeReady D x P Q (Exterior (D.point x) u v) w := by
  intro H p y fx fp fq fy hx hy
  have hp : p P - D.point x = u := by rw [fp,eu]
  have hq : p Q - D.point x = v := by rw [fq,ev]
  apply splitDirection_of_sector _ _ hu hv
  · intro a ha hay
    rw [fx]
    by_cases h : p a ∈ Exterior (D.point x) u v
    · rcases h with h | h
      · exact .inl h.le
      · exact .inr h.le
    refine (boundary_cells fx hp hq hc ha ?_).1
    intro e
    exact (hx _ e hay).imp_right (fun t => t.resolve_right h)
  · intro a ha hax
    rw [fx]
    exact (boundary_cells (fy.trans fx) hp hq hc ha (fun e => hy _ e hax)).2

private theorem swapped_wedge (D : StraightLineDrawing G) {x P Q : V}
    {u v w : Point}
    (eu : D.point P - D.point x = u) (ev : D.point Q - D.point x = v)
    (hc : 0 ≤ cross u v) (hu : 0 < cross u w) (hv : 0 < cross w v) :
    WedgeReady D x P Q (Interior (D.point x) u v) (-w) := by
  intro H p y fx fp fq fy hx hy
  have hp : p P - D.point x = u := by rw [fp,eu]
  have hq : p Q - D.point x = v := by rw [fq,ev]
  apply splitDirection_swap fy.symm
  apply splitDirection_of_sector _ _ hu hv
  · intro a ha hax
    rw [fy,fx]
    exact (boundary_cells (fy.trans fx) hp hq hc ha (fun e => hy _ e hax)).1
  · intro a ha hay
    rw [fy,fx]
    by_cases h : p a ∈ Interior (D.point x) u v
    · exact ⟨h.1.le,h.2.le⟩
    refine (boundary_cells fx hp hq hc ha ?_).2
    intro e
    exact (hx _ e hay).imp_right (fun t => t.resolve_right h)

private theorem sum_inside {u v : Point} (h : 0 < cross u v) :
    0 < cross u (u+v) ∧ 0 < cross (u+v) v := by
  have hu : cross u (u+v) = cross u v := by
    change u.1*(u.2+v.2) - u.2*(u.1+v.1) = u.1*v.2-u.2*v.1
    ring
  have hv : cross (u+v) v = cross u v := by
    change (u.1+v.1)*v.2 - (u.2+v.2)*v.1 = u.1*v.2-u.2*v.1
    ring
  rw [hu,hv]
  exact ⟨h,h⟩

private theorem between_vectors (D : StraightLineDrawing G) {x P Q : V}
    (hP : G.Adj x P) (hQ : G.Adj x Q) (hpq : P ≠ Q)
    (hc : 0 ≤ cross (D.point P - D.point x) (D.point Q - D.point x)) :
    ∃ w, 0 < cross (D.point P - D.point x) w ∧ 0 < cross w (D.point Q - D.point x) := by
  rcases hc.eq_or_lt with h|h
  · obtain ⟨t,ht,hv⟩ := cross_zero_opposite D hP hQ hpq h.symm
    let u := D.point P - D.point x
    let w : Point := (-u.2,u.1)
    have hrot : 0 < cross u w := by
      change 0 < u.1 * u.1 - u.2 * -u.2
      have hn : u ≠ 0 := sub_ne_zero.mpr (D.injective.ne hP.ne.symm)
      by_cases hu1 : u.1 = 0
      · have hu2 : u.2 ≠ 0 := fun he => hn (Prod.ext hu1 he)
        nlinarith [sq_pos_of_ne_zero hu2]
      · nlinarith [sq_pos_of_ne_zero hu1, sq_nonneg u.2]
    refine ⟨w,hrot,?_⟩
    rw [hv, det_reverse, det_scale]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos ht hrot)
  · exact ⟨_,sum_inside h⟩

/-- For an ordered pair of rays with a third neighbor, the home ray lies
strictly outside at least one boundary, or strictly inside both. If the
pair is straight its order can be reversed to put the third ray outside. -/
private theorem ordered_guard (D : StraightLineDrawing G) {x P Q Z : V}
    (hP : G.Adj x P) (hQ : G.Adj x Q) (hZ : G.Adj x Z)
    (hpq : P ≠ Q) (hzp : Z ≠ P) (hzq : Z ≠ Q)
    (hc : 0 ≤ cross (D.point P - D.point x) (D.point Q - D.point x)) :
    ∃ (U : Set Point) (w : Point), IsOpen U ∧ D.point Z ∈ U ∧ WedgeReady D x P Q U w := by
  let u := D.point P - D.point x
  let v := D.point Q - D.point x
  let z := D.point Z - D.point x
  obtain ⟨w,hu,hv⟩ := between_vectors D hP hQ hpq hc
  by_cases hout : cross u z < 0 ∨ cross z v < 0
  · exact ⟨Exterior (D.point x) u v, w, open_exterior _ _ _, hout,
      direct_wedge D rfl rfl hc hu hv⟩
  have hz₁ : 0 ≤ cross u z := le_of_not_gt fun h => hout (.inl h)
  have hz₂ : 0 ≤ cross z v := le_of_not_gt fun h => hout (.inr h)
  rcases hc.eq_or_lt with h|h
  · have hz₁' : 0 < cross u z :=
      lt_of_le_of_ne hz₁ (Ne.symm (third_off_line D hP hQ hZ hpq hzp hzq h.symm))
    have hvu : 0 ≤ cross v u := by
      rw [det_reverse u v]
      change 0 = cross u v at h
      rw [← h,neg_zero]
    obtain ⟨w',hv',hu'⟩ := between_vectors D hQ hP hpq.symm hvu
    have hm : cross z u < 0 := by
      rw [det_reverse u z]
      exact neg_neg_of_pos hz₁'
    exact ⟨Exterior (D.point x) v u, w', open_exterior _ _ _, Or.inr hm,
      wedge_exchange (direct_wedge D rfl rfl hvu hv' hu')⟩
  · have hz₁' : 0 < cross u z := by
      refine lt_of_le_of_ne hz₁ ?_
      intro he
      obtain ⟨t,ht,heq⟩ := cross_zero_opposite D hP hZ hzp.symm he.symm
      have heq' : cross z v = t * cross u v := by
        change z = t • u at heq
        rw [heq, det_scale]
      rw [heq'] at hz₂
      exact (mul_neg_of_neg_of_pos ht h).not_ge hz₂
    have hz₂' : 0 < cross z v := by
      refine lt_of_le_of_ne hz₂ ?_
      intro he
      have hvz : cross v z = 0 := by rw [det_reverse z v, ←he,neg_zero]
      obtain ⟨t,ht,heq⟩ := cross_zero_opposite D hQ hZ hzq.symm hvz
      have heq' : cross u z = t * cross u v := by
        change z = t • v at heq
        rw [heq, det_reverse, det_scale, det_reverse u v]
        ring
      rw [heq'] at hz₁
      exact (mul_neg_of_neg_of_pos ht h).not_ge hz₁
    exact ⟨Interior (D.point x) u v, -w, open_interior _ _ _, And.intro hz₁' hz₂',
      swapped_wedge D rfl rfl hc hu hv⟩

/-- Stage 2. Choose the guard and the displacement direction on the
skeleton alone. Under the guard, any additional ray satisfies the same
sector conditions as the original third ray. -/
theorem wedge_guard (D : StraightLineDrawing G) {x P Q Z : V}
    (hP : G.Adj x P) (hQ : G.Adj x Q) (hZ : G.Adj x Z)
    (hpq : P ≠ Q) (hzp : Z ≠ P) (hzq : Z ≠ Q) :
    ∃ (U : Set Point) (w : Point), IsOpen U ∧ D.point Z ∈ U ∧ WedgeReady D x P Q U w := by
  rcases le_total 0 (cross (D.point P-D.point x) (D.point Q-D.point x)) with h | h
  · exact ordered_guard D hP hQ hZ hpq hzp hzq h
  · have hc : 0 ≤ cross (D.point Q-D.point x) (D.point P-D.point x) := by
      rw [det_reverse]
      exact neg_nonneg.mpr h
    obtain ⟨U,w,hU,hz,hR⟩ := ordered_guard D hQ hP hZ hpq.symm hzq hzp hc
    exact ⟨U,w,hU,hz,wedge_exchange hR⟩

private theorem wedge_two (D : StraightLineDrawing G) {x P Q : V}
    (hP : G.Adj x P) (hQ : G.Adj x Q) (hpq : P ≠ Q) :
    ∃ (U : Set Point) (w : Point), WedgeReady D x P Q U w := by
  rcases le_total 0 (cross (D.point P-D.point x) (D.point Q-D.point x)) with h | h
  · obtain ⟨w,hu,hv⟩ := between_vectors D hP hQ hpq h
    exact ⟨_,w,direct_wedge D rfl rfl h hu hv⟩
  · have hc : 0 ≤ cross (D.point Q-D.point x) (D.point P-D.point x) := by
      rw [det_reverse]
      exact neg_nonneg.mpr h
    obtain ⟨w,hu,hv⟩ := between_vectors D hQ hP hpq.symm hc
    exact ⟨_,w,wedge_exchange (direct_wedge D rfl rfl hc hu hv)⟩

/-- The unguarded wedge step for a base with at most three neighbors. -/
theorem wedge_direction (D : StraightLineDrawing G) {x P Q : V}
    (hP : G.Adj x P) (hQ : G.Adj x Q) (hpq : P ≠ Q)
    (H : SimpleGraph V) (p : V → Point) (y : V)
    (hfix : ∀ a, a ≠ y → p a = D.point a)
    (hxy : x ≠ y) (hPy : P ≠ y) (hQy : Q ≠ y)
    (hpy : p y = p x)
    (hx : ∀ a, H.Adj x a → a ≠ y → G.Adj x a)
    (hthree : ∀ a b, G.Adj x a → G.Adj x b → a ≠ P → a ≠ Q → b ≠ P → b ≠ Q → a = b)
    (hy : ∀ a, H.Adj y a → a ≠ x → a = P ∨ a = Q) :
    ∃ w, SplitDirection H p x y w := by
  by_cases he : ∃ Z, G.Adj x Z ∧ Z ≠ P ∧ Z ≠ Q
  · obtain ⟨Z,hZ,hzp,hzq⟩ := he
    obtain ⟨U,w,_,hz,hR⟩ := wedge_guard D hP hQ hZ hpq hzp hzq
    refine ⟨w,hR H p y (hfix x hxy) (hfix P hPy) (hfix Q hQy) hpy ?_ hy⟩
    intro a ha hay
    rcases eq_or_ne a P with h|h
    · exact .inl h
    rcases eq_or_ne a Q with k|k
    · exact .inr (.inl k)
    refine .inr (.inr ?_)
    rw [hfix a hay,hthree a Z (hx a ha hay) hZ h k hzp hzq]
    exact hz
  · obtain ⟨U,w,hR⟩ := wedge_two D hP hQ hpq
    refine ⟨w,hR H p y (hfix x hxy) (hfix P hPy) (hfix Q hQy) hpy ?_ hy⟩
    intro a ha hay
    rcases eq_or_ne a P with h|h
    · exact .inl h
    rcases eq_or_ne a Q with k|k
    · exact .inr (.inl k)
    exact False.elim (he ⟨a,hx a ha hay,h,k⟩)

end Lax366914Proofs.Geo
