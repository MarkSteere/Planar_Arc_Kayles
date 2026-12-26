import Lax512824Proofs.GeoRoles.Separation

/-! A midpoint has the two different ends of its gap as neighbors.
A bend is strictly inside the passage list, so there are gaps on both
sides. Every box part already has two neighbors inside its own box. -/
namespace Lax512824Proofs.GeoRoles.DrawingReview

private theorem consecutive {α : Type} {x y : α} {xs : List α} :
    (x,y) ∈ steps xs ↔ ∃ l r, xs = l ++ x :: y :: r := by
  induction xs with
  | nil => simp [steps]
  | cons a xs ih =>
    constructor
    · intro h
      cases xs with
      | nil => simp [steps] at h
      | cons b bs =>
        change (x,y) ∈ (a,b) :: steps (b :: bs) at h
        rcases List.mem_cons.mp h with hh | hh
        · cases hh
          exact ⟨[],bs,rfl⟩
        · obtain ⟨l,r,eq⟩ := ih.mp hh
          exact ⟨a :: l,r,by rw [eq]; rfl⟩
    · rintro ⟨l,r,eq⟩
      cases l with
      | nil =>
        cases eq
        exact List.mem_cons_self
      | cons b l =>
        obtain ⟨_,h⟩ := List.cons.inj eq
        have hm := ih.mpr ⟨l,r,h⟩
        cases xs with
        | nil => simp [steps] at hm
        | cons c cs => exact List.mem_cons_of_mem _ hm

private def atBend (p : Passage) : Bool :=
  match p.1, p.2 with
  | .bend _, _ | _, .bend _ => true
  | _, _ => false

private theorem no_bend_at_box (r : Order) (fwd : Bool) (cs : List Box)
    (key : Box → Nat) (i j : Part) :
    (orderedLeg r fwd cs key i j).countP atBend = 0 := by
  refine List.countP_eq_zero.mpr ?_
  intro p hp
  obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hp
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  exact Bool.false_ne_true

private theorem one_bend (r : Order) (cs : List Box) (o : Occ) :
    (passages r cs o).countP atBend = 1 := by
  simp only [passages, List.countP_append]
  split <;> simp [no_bend_at_box, List.countP_cons, atBend]

private theorem distinct_ends (f : Matrix) {s t : Site} (h : (s,t) ∈ f.diagram.links) :
    s ≠ t := by
  rintro rfl
  obtain ⟨o, _, ho⟩ := List.mem_flatMap.mp h
  obtain ⟨ha,hb⟩ := gap_kinds f.order f.diagram.boxes o (s,s) ho
  cases s with
  | base b => cases b <;> simp [GapSource, GapTarget] at ha hb
  | box c i => cases i <;> simp [GapSource, GapTarget] at ha hb
  | bend o' =>
    obtain ⟨⟨⟨p,q⟩,⟨u,v⟩⟩,hs,eq⟩ := List.mem_map.mp ho
    change (q,u) = (Site.bend o', Site.bend o') at eq
    cases eq
    obtain ⟨l,r,he⟩ := consecutive.mp hs
    have hh := one_bend f.order (crossings f.order f.occurrences) o
    rw [he, List.countP_append, List.countP_cons, List.countP_cons] at hh
    cases p <;> simp [atBend] at hh <;> omega

private theorem flanked (x d y : Passage) (u v : List Passage) :
    ∃ a b, (a,d) ∈ steps ([x] ++ u ++ [d] ++ v ++ [y]) ∧
           (d,b) ∈ steps ([x] ++ u ++ [d] ++ v ++ [y]) := by
  have hl : [x] ++ u ≠ [] := by simp
  have hr : v ++ [y] ≠ [] := by simp
  obtain ⟨l, eql⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hl)
  obtain ⟨b,r,eqr⟩ := List.exists_cons_of_ne_nil hr
  rw [List.append_assoc _ v [y], eql, eqr]
  refine ⟨([x] ++ u).getLast hl, b, consecutive.mpr ⟨l,b::r,?_⟩, consecutive.mpr ⟨l ++ [([x] ++ u).getLast hl],r,?_⟩⟩
  all_goals simp

private theorem links_at_bend (f : Matrix) (o : Occ) (ho : o ∈ f.occurrences) :
    ∃ s t, (s, Site.bend o) ∈ f.diagram.links ∧ (Site.bend o, t) ∈ f.diagram.links := by
  have h : ∃ a b, (a, (Site.bend o, Site.bend o)) ∈ steps (passages f.order f.diagram.boxes o) ∧
                  ((Site.bend o, Site.bend o), b) ∈ steps (passages f.order f.diagram.boxes o) := by
    unfold passages
    exact flanked _ _ _ _ _
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨a.2, b.1, List.mem_flatMap.mpr ⟨o,ho,List.mem_map.mpr ⟨_,ha,rfl⟩⟩,
    List.mem_flatMap.mpr ⟨o,ho,List.mem_map.mpr ⟨_,hb,rfl⟩⟩⟩

private theorem halves {g : Diagram} {a b : Site} (h : (a,b) ∈ g.links) :
    (.site a, .mid a b) ∈ g.arcs ∧ (.mid a b, .site b) ∈ g.arcs :=
  ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨(a,b),h,by simp [gapEdges]⟩),
   List.mem_append_right _ (List.mem_flatMap.mpr ⟨(a,b),h,by simp [gapEdges]⟩)⟩

private theorem box_pair (i : Part) :
    ∃ j k, j ≠ k ∧ (i,j) ∈ Part.edges ∧ (k,i) ∈ Part.edges := by
  cases i with
  | a => exact ⟨.m,.q,by decide⟩
  | b => exact ⟨.m,.p,by decide⟩
  | m => exact ⟨.z,.a,by decide⟩
  | z => exact ⟨.d,.m,by decide⟩
  | d => exact ⟨.g,.z,by decide⟩
  | g => exact ⟨.p,.d,by decide⟩
  | h => exact ⟨.q,.d,by decide⟩
  | p => exact ⟨.b,.g,by decide⟩
  | q => exact ⟨.a,.h,by decide⟩

private theorem box_arc {g : Diagram} {c : Box} (hc : c ∈ g.boxes)
    {i j : Part} (hij : (i,j) ∈ Part.edges) : (xr c i, xr c j) ∈ g.arcs :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨(i,j),hij,rfl⟩⟩))

/-- Every listed role off the base has two distinct neighbors. -/
theorem n1 (f : Matrix) (x : Role) (hx : x ∈ f.diagram.roles) (h : ∀ b, x ≠ br b) :
    ∃ y z : Role, y ≠ z ∧
      ((x,y) ∈ f.diagram.arcs ∨ (y,x) ∈ f.diagram.arcs) ∧
      ((x,z) ∈ f.diagram.arcs ∨ (z,x) ∈ f.diagram.arcs) := by
  simp only [Diagram.roles, List.mem_append, or_assoc] at hx
  rcases hx with base | box | bend | mid
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp base
    exact (h b rfl).elim
  · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp box
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    obtain ⟨j,k,hjk,hij,hki⟩ := box_pair i
    exact ⟨xr c j, xr c k, by simp [xr,hjk], Or.inl (box_arc hc hij), Or.inr (box_arc hc hki)⟩
  · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp bend
    obtain ⟨a,b,ha,hb⟩ := links_at_bend f o ho
    exact ⟨.mid a (.bend o), .mid (.bend o) b, by simp [distinct_ends f ha],
      Or.inr (halves ha).2, Or.inl (halves hb).1⟩
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp mid
    exact ⟨.site a, .site b, by simp [distinct_ends f hab],
      Or.inr (halves hab).1, Or.inl (halves hab).2⟩

end Lax512824Proofs.GeoRoles.DrawingReview
