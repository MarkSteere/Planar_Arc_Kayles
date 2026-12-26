import Lax512824Proofs.GeoRoles.PrinterCompare

/-!
Reading the relative ranks of the return ends from the matrix.
Filtering out all other base roles leaves three blocks in order.
-/
namespace Lax512824Proofs.GeoRoles.PrinterProof
open Printer DrawingReview

private def endpoint : Base → Bool
  | .marker _ | .pick _ => true
  | _ => false

private theorem filtered_chain (xs : List Occ) (square delay : Occ → Base)
    (hs : ∀ t, endpoint (square t) = true) (hd : ∀ t, endpoint (delay t) = false) :
    (separated square delay xs).filter endpoint = xs.map square := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    simp only [separated, List.filter_cons, hs, ↓reduceIte, List.map_cons, List.cons.injEq,
      true_and, List.filter_flatMap, hd, Bool.false_eq_true, List.filter_nil]
    induction xs with
    | nil => rfl
    | cons t ts ih => simp [ih]

private def markers (f : Matrix) (s : Bool) : List Occ :=
  f.variables.flatMap fun v => f.occurrences.filter fun o => o.col == 2*v + s.toNat

private theorem filtered_branch (f : Matrix) (v : Nat) (s : Bool) :
    (f.branch v s).filter endpoint =
      (f.occurrences.filter fun o => o.col == 2*v + s.toNat).map Base.marker := by
  have hs := fun xs => filtered_chain xs Base.marker Base.between (fun _ => rfl) (fun _ => rfl)
  have hl : (if v % 2 == 1 then [Base.lead v s] else []).filter endpoint = [] := by
    split <;> rfl
  simp only [Matrix.branch, List.filter_append, hl, List.nil_append]
  cases f.occurrences.filter (fun o => o.col == 2*v + s.toNat) with
  | nil => rfl
  | cons t ts => exact hs (t :: ts)

private theorem filtered_selectors (f : Matrix) :
    (f.selectors.flatMap f.block).filter endpoint = f.occurrences.map Base.pick := by
  by_cases hz : f.count = 0
  · simp [Matrix.selectors, Matrix.block, Matrix.choices, Matrix.occurrences, hz, endpoint]
  have hs := fun xs => filtered_chain xs Base.pick Base.skipLiteral (fun _ => rfl) (fun _ => rfl)
  have hm : max 1 f.count = f.count := by omega
  rw [Matrix.selectors, hm, List.filter_flatMap, Matrix.occurrences, List.map_flatMap]
  apply congrArg (fun h : Nat → List Base => (List.range f.count).flatMap h)
  funext j
  have hl : (if j+1 < f.count then [Base.skipClause j] else []).filter endpoint = [] := by
    split <;> rfl
  simp only [Matrix.block, List.filter_append, hl, List.append_nil, Matrix.choices,
    beq_iff_eq, hz, ↓reduceIte]
  cases f.row j with
  | nil => rfl
  | cons t ts => exact hs (t :: ts)

private theorem filtered_order (f : Matrix) :
    f.order.filter endpoint =
      (markers f true).map Base.marker ++ f.occurrences.map Base.pick ++
      ((markers f false).map Base.marker).reverse := by
  have hb (v : Nat) : (bridgeList v).filter endpoint = [] := by
    unfold bridgeList
    split <;> rfl
  simp only [Matrix.order, List.filter_append, filtered_selectors, List.filter_reverse]
  simp [markers, List.map_flatMap, List.filter_flatMap, filtered_branch, endpoint, hb]

/-- The picks follow row order, with ties broken by column. -/
theorem row_pairs (f : Matrix) :
    f.occurrences.Pairwise (fun o t => rowFirst o t = true) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    apply List.pairwise_map.mpr
    apply (List.pairwise_lt_range.filter _).imp
    intro a b hab
    simp [rowFirst, hab]
  · apply List.pairwise_lt_range.imp
    intro i j hij x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    simp [rowFirst, hij]

private theorem marker_sign {f : Matrix} {s : Bool} {o : Occ} (h : o ∈ markers f s) :
    positive o = s := by
  obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h
  have hc := beq_iff_eq.mp (List.mem_filter.mp hv).2
  cases s <;> simp [positive, hc, Nat.add_mod]

private theorem marker_pairs (f : Matrix) (s : Bool) :
    (markers f s).Pairwise (fun o t => colFirst o t = true) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro v _
    apply ((row_pairs f).filter _).imp_of_mem
    intro o t ho ht h
    have h₁ := beq_iff_eq.mp (List.mem_filter.mp ho).2
    have h₂ := beq_iff_eq.mp (List.mem_filter.mp ht).2
    simp only [rowFirst, colFirst, decide_eq_true_iff] at h ⊢
    omega
  · apply List.pairwise_lt_range.imp
    intro i j hij o ho t ht
    have h₁ := beq_iff_eq.mp (List.mem_filter.mp ho).2
    have h₂ := beq_iff_eq.mp (List.mem_filter.mp ht).2
    rw [colFirst, decide_eq_true_iff]
    exact Or.inl (by omega)

private theorem endpoint_pairs (f : Matrix) :
    (f.order.filter endpoint).Pairwise (fun x y => before x y = true) := by
  rw [filtered_order, List.pairwise_append, List.pairwise_append]
  refine ⟨⟨?_, List.pairwise_map.mpr (row_pairs f), ?_⟩, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    apply (marker_pairs f true).imp_of_mem
    intro o t ho ht h
    simp [before, markerFirst, marker_sign ho, marker_sign ht, h]
  · intro x hx y hy
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy
    exact marker_sign ho
  · apply List.pairwise_reverse.mpr
    apply List.pairwise_map.mpr
    apply (marker_pairs f false).imp_of_mem
    intro o t ho ht h
    simp [before, markerFirst, marker_sign ho, marker_sign ht, h]
  · intro x hx y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
    rcases List.mem_append.mp hx with hm | hp
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hm
      simp [before, markerFirst, marker_sign ho, marker_sign ht]
    · obtain ⟨o, _, rfl⟩ := List.mem_map.mp hp
      simp [before, marker_sign ht]

private theorem ordered (f : Matrix) {x y : Base}
    (hx : x ∈ f.order) (hy : y ∈ f.order) (ex : endpoint x = true) (ey : endpoint y = true)
    (hlt : f.order.idxOf x < f.order.idxOf y) : before x y = true := by
  have ix := List.idxOf_lt_length_iff.mpr hx
  have iy := List.idxOf_lt_length_iff.mpr hy
  have h := List.pairwise_iff_getElem.mp (List.pairwise_filter.mp (endpoint_pairs f)) _ _ ix iy hlt
  rw [List.getElem_idxOf ix, List.getElem_idxOf iy] at h
  exact h ex ey

private theorem before_rank (f : Matrix) {x y : Base}
    (hx : x ∈ f.order) (hy : y ∈ f.order) (ex : endpoint x = true) (ey : endpoint y = true)
    (asym : before x y = true → before y x = true → False) :
    before x y = true ↔ f.order.idxOf x < f.order.idxOf y := by
  refine ⟨?_, ordered f hx hy ex ey⟩
  intro h
  rcases Nat.lt_trichotomy (f.order.idxOf x) (f.order.idxOf y) with lt | eq | gt
  · exact lt
  · have e := rank_inj hx hy eq
    subst y
    exact False.elim (asym h h)
  · exact False.elim (asym h (ordered f hy hx ey ex gt))

theorem r1 (f : Matrix) : PrinterCompare.AstraR1 f := by
  intro o ho t ht
  refine before_rank f (f.pick_mem ho) (f.pick_mem ht) rfl rfl ?_
  simp only [before, rowFirst, decide_eq_true_iff]
  omega

theorem r2 (f : Matrix) : PrinterCompare.AstraR2 f := by
  intro o ho t ht
  refine before_rank f (f.marker_mem ho) (f.pick_mem ht) rfl rfl ?_
  simp [before]

theorem r3 (f : Matrix) : PrinterCompare.AstraR3 f := by
  intro o ho t ht
  refine before_rank f (f.marker_mem ho) (f.marker_mem ht) rfl rfl ?_
  simp only [before, PrinterCompare.markerFirst_iff]
  omega

end Lax512824Proofs.GeoRoles.PrinterProof
