import Lax512824Proofs.GeoRoles.RankDefs

/-!
With eight units of space between sites, inserting each midpoint
leaves four units on either side. Measure progress in travel order,
including on a decreasing return.
-/
namespace Lax512824Proofs.GeoRoles.DrawingReview

private def OrderedFrom (r : Order) (o : Occ) (l : Leg) (a : Role) (xs : List Role) : Prop :=
  (∀ x ∈ xs, onLeg r o l (x.point r) ∧ travel r o l a ≤ travel r o l x) ∧
  xs.Pairwise (fun x y => travel r o l x + 4 ≤ travel r o l y)

private theorem prepend_one {r : Order} {o : Occ} {l : Leg} {a b : Role} {xs : List Role}
    (ha : onLeg r o l (a.point r)) (hab : travel r o l a + 4 ≤ travel r o l b)
    (h : OrderedFrom r o l b xs) : OrderedFrom r o l a (a :: xs) := by
  have h' (x : Role) (hx : x ∈ xs) : travel r o l a + 4 ≤ travel r o l x :=
    Int.le_trans hab (h.1 x hx).2
  refine ⟨?_,List.pairwise_cons.mpr ⟨h',h.2⟩⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | ht
  · exact ⟨ha,Int.le_refl _⟩
  · exact ⟨(h.1 x ht).1, by have := h' x ht; omega⟩

private theorem prepend_gap {r : Order} {o : Occ} {l : Leg} {a b : Site} {xs : List Role}
    (ha : onLeg r o l (a.point r)) (hb : onLeg r o l (b.point r))
    (hab : travel r o l (.site a) + 8 ≤ travel r o l (.site b))
    (h : OrderedFrom r o l (.site b) xs) :
    OrderedFrom r o l (.site a) (.site a :: .mid a b :: xs) := by
  have hm : onLeg r o l ((Role.mid a b).point r) := by
    cases l <;> simp only [onLeg, Role.point, midpoint] at ha hb ⊢ <;> omega
  have gap : travel r o l (.site a) + 4 ≤ travel r o l (.mid a b) ∧
      travel r o l (.mid a b) + 4 ≤ travel r o l (.site b) := by
    cases l <;> cases e : increasing r o <;>
      simp [travel,e,Role.point,midpoint] at hab ⊢ <;> omega
  exact prepend_one ha gap.1 (prepend_one hm gap.2 h)

/-- A leg with this first and last site, these port pairs and no other
passages has enough room for all intervening gap midpoints. -/
theorem through_spacing {r : Order} {o : Occ} {l : Leg} {a b : Site} {ps : List Passage}
    (ha : onLeg r o l (a.point r)) (hb : onLeg r o l (b.point r))
    (hab : travel r o l (.site a) + 8 ≤ travel r o l (.site b))
    (hp : ∀ p ∈ ps, onLeg r o l (p.1.point r) ∧ onLeg r o l (p.2.point r) ∧
      travel r o l (.site a) + 8 ≤ travel r o l (.site p.1) ∧
      travel r o l (.site p.2) + 8 ≤ travel r o l (.site b) ∧
      travel r o l (.site p.2) = travel r o l (.site p.1) + 8)
    (hs : ps.Pairwise (fun p q => travel r o l (.site p.2) + 8 ≤ travel r o l (.site q.1))) :
    (∀ x ∈ through b a ps, onLeg r o l (x.point r)) ∧
    (through b a ps).Pairwise (fun x y => travel r o l x + 4 ≤ travel r o l y) := by
  suffices OrderedFrom r o l (.site a) (through b a ps) from
    ⟨fun x hx => (this.1 x hx).1, this.2⟩
  induction ps generalizing a with
  | nil =>
    apply prepend_gap ha hb hab
    exact ⟨fun x hx => by cases List.mem_singleton.mp hx; exact ⟨hb,Int.le_refl _⟩,
      List.pairwise_singleton _ _⟩
  | cons p rest ih =>
    obtain ⟨u,v⟩ := p
    obtain ⟨hu,hv,hau,hvb,huv⟩ := hp (u,v) (List.mem_cons_self)
    obtain ⟨hu',hrest⟩ := List.pairwise_cons.mp hs
    rw [through]
    refine prepend_gap ha hu hau (prepend_one hu ?_ (ih hv hvb ?_ hrest))
    · exact Int.le_trans (Int.add_le_add_left (by decide : (4:Int) ≤ 8) _) (Int.le_of_eq huv.symm)
    · intro p hmem
      obtain ⟨h₁,h₂,_,h₃⟩ := hp p (List.mem_cons_of_mem _ hmem)
      exact ⟨h₁,h₂, hu' p hmem, h₃⟩

end Lax512824Proofs.GeoRoles.DrawingReview
