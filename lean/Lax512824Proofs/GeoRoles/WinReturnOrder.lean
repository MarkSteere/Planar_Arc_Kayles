import Lax512824Proofs.GeoRoles.Plane

/-! A literal return has one bend and meets each of its boxes just once.
Give all parts of a box the same name, including its departing midpoint. -/

namespace Lax512824Proofs.GeoRoles.WinnerReview
open Lax512824Proofs.GeoRoles.DrawingReview

def homeOf : Site → Site
  | .box c _ => .box c .m
  | x => x

def labelOf (p : Passage) : Site := homeOf p.1

/-- The internal passages, in the order from pick to marker. -/
def interior (f : Matrix) (o : Occ) : List Passage :=
  let d := (Site.bend o, Site.bend o)
  let h := ports f o .horizontal
  let v := ports f o .vertical
  if increasing f.order o then h ++ d :: v else v ++ d :: h

theorem inside_return (f : Matrix) (o : Occ) :
    passages f.order f.diagram.boxes o =
      (.base (.pick o), .base (.pick o)) :: interior f o ++
        [(.base (.marker o), .base (.marker o))] := by
  unfold passages interior
  cases eq : increasing f.order o <;> simp [ports, eq]

private theorem leg_labels (f : Matrix) (o : Occ) (l : Leg) :
    ((ports f o l).map labelOf).Nodup := by
  have norm (p : Passage) :
      legRank f.order l p = legRank f.order l (labelOf p, labelOf p) := by
    cases p with
    | mk a b => cases a <;> rfl
  apply List.pairwise_map.mpr
  apply (port_order f o l).imp
  intro p q h e
  rw [norm p, norm q, e] at h
  unfold precedes at h
  split at h <;> exact Nat.lt_irrefl _ h

private theorem separate_legs (f : Matrix) (o : Occ) (ho : o ∈ f.occurrences)
    (x : Site) (hh : x ∈ (ports f o .horizontal).map labelOf)
    (hv : x ∈ (ports f o .vertical).map labelOf) : False := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hh
  obtain ⟨q,hq,e⟩ := List.mem_map.mp hv
  obtain ⟨c,hc,hhh,rfl⟩ := (c2 f o ho p).1.mp hp
  obtain ⟨d,_,vvv,rfl⟩ := (c2 f o ho q).2.mp hq
  have de : d = c := by simpa [labelOf, homeOf] using e
  subst d
  have lt := ((box_iff f c.vert c.horiz).mp hc).2.2.1
  rw [hhh,vvv] at lt
  exact Nat.lt_irrefl _ lt

theorem interior_nodup (f : Matrix) (o : Occ) (ho : o ∈ f.occurrences) :
    ((interior f o).map labelOf).Nodup := by
  have bend (l : Leg) : Site.bend o ∉ (ports f o l).map labelOf := by
    intro h
    obtain ⟨p,hp,e⟩ := List.mem_map.mp h
    cases l with
    | horizontal => obtain ⟨_,_,_,rfl⟩ := (c2 f o ho p).1.mp hp; cases e
    | vertical => obtain ⟨_,_,_,rfl⟩ := (c2 f o ho p).2.mp hp; cases e
  have join (l k : Leg)
      (sep : ∀ x ∈ (ports f o l).map labelOf, x ∈ (ports f o k).map labelOf → False) :
      (((ports f o l) ++ (Site.bend o,Site.bend o) :: ports f o k).map labelOf).Nodup := by
    rw [List.map_append, List.map_cons]
    refine nd_append (leg_labels f o l) (List.nodup_cons.mpr ⟨bend k,leg_labels f o k⟩) ?_
    intro x hx h
    rcases List.mem_cons.mp h with rfl | hk
    · exact bend l hx
    · exact sep x hx hk
  unfold interior
  split
  · exact join .horizontal .vertical (separate_legs f o ho)
  · exact join .vertical .horizontal (fun x hv hh => separate_legs f o ho x hh hv)

theorem interior_cases (f : Matrix) (o : Occ) (ho : o ∈ f.occurrences)
    (p : Passage) (hp : p ∈ interior f o) :
    p = (.bend o,.bend o) ∨
    ∃ c ∈ f.diagram.boxes, p = (.box c .a,.box c .g) ∨ p = (.box c .b,.box c .h) := by
  have hor (h : p ∈ ports f o .horizontal) :
      ∃ c ∈ f.diagram.boxes, p = (.box c .a,.box c .g) ∨ p = (.box c .b,.box c .h) := by
    obtain ⟨c,hc,_,e⟩ := (c2 f o ho p).1.mp h
    exact ⟨c,hc,Or.inl e⟩
  have ver (h : p ∈ ports f o .vertical) :
      ∃ c ∈ f.diagram.boxes, p = (.box c .a,.box c .g) ∨ p = (.box c .b,.box c .h) := by
    obtain ⟨c,hc,_,e⟩ := (c2 f o ho p).2.mp h
    exact ⟨c,hc,Or.inr e⟩
  unfold interior at hp
  split at hp <;> simp only [List.mem_append,List.mem_cons] at hp
  · exact hp.elim (fun h => Or.inr (hor h)) (Or.imp_right ver)
  · exact hp.elim (fun h => Or.inr (ver h)) (Or.imp_right hor)

end Lax512824Proofs.GeoRoles.WinnerReview
