import Lax512824Proofs.GeoRoles.Ranks

/-! A return consists of two legs meeting at their common bend. Within a
leg, each pair of successive positions is a gap half or a pair of ports. -/
namespace Lax512824Proofs.GeoRoles.DrawingReview

private theorem steps_join {α : Type} (xs : List α) (b : α) (ys : List α) :
    steps (xs ++ [b] ++ ys) = steps (xs ++ [b]) ++ steps (b :: ys) := by
  induction xs with
  | nil => simp [steps]
  | cons a xs ih =>
    cases xs with
    | nil => simp [steps]
    | cons d xs => simp [steps] at ih ⊢; exact ih

theorem c1 : ∀ f : Matrix, ∀ o ∈ f.occurrences,
  gaps f.order f.diagram.boxes o =
    if increasing f.order o then
      legGaps f o .horizontal ++ legGaps f o .vertical
    else legGaps f o .vertical ++ legGaps f o .horizontal := by
  intro f o _
  cases hi : increasing f.order o <;>
    simp only [gaps, passages, hi, Bool.false_eq_true, ↓reduceIte, legGaps, ports,
      firstSite, lastSite, firstLeg, Bool.not_false, Bool.not_true] <;>
    rw [List.append_assoc (_ ++ [_]) _ [_]] <;>
    rw [steps_join, List.map_append] <;> rfl

private theorem leg_iff (r : Order) (fw : Bool) (cs : List Box) (key : Box → Nat)
    (s t : Part) (bound : ∀ c ∈ cs, key c < r.length) (p : Passage) :
    p ∈ orderedLeg r fw cs key s t ↔
      ∃ c ∈ cs, p = (.box c s, .box c t) := by
  unfold orderedLeg
  constructor
  · intro h
    obtain ⟨_,_,he⟩ := List.mem_flatMap.mp h
    obtain ⟨c,hc,e⟩ := List.mem_map.mp he
    exact ⟨c,(List.mem_filter.mp hc).1,e.symm⟩
  · rintro ⟨c,hc,rfl⟩
    refine List.mem_flatMap.mpr ⟨key c, ?_, List.mem_map.mpr ⟨c,?_,rfl⟩⟩
    · split <;> simp [bound c hc]
    · simp [hc]

theorem c2 : ∀ f : Matrix, ∀ o ∈ f.occurrences, ∀ p : Passage,
  (p ∈ ports f o .horizontal ↔ ∃ c ∈ f.diagram.boxes,
    c.horiz = o ∧ p = (.box c .a, .box c .g)) ∧
  (p ∈ ports f o .vertical ↔ ∃ c ∈ f.diagram.boxes,
    c.vert = o ∧ p = (.box c .b, .box c .h)) := by
  intro f o _ p
  constructor
  · rw [ports, leg_iff]
    · simp [and_assoc]
    · rintro ⟨v,h⟩ hc
      have hv := ((box_iff f v h).mp (List.mem_filter.mp hc).1).1
      exact (a1 f v hv).2.2.2.2
  · rw [ports, leg_iff]
    · simp [and_assoc]
    · rintro ⟨v,h⟩ hc
      have hh := ((box_iff f v h).mp (List.mem_filter.mp hc).1).2.1
      obtain ⟨_,_,_,lt,bd⟩ := a1 f h hh
      exact Nat.lt_trans lt bd

private theorem through_head (a b : Site) (ps : List Passage) :
    ∃ xs, through b a ps = .site a :: xs := by
  cases ps <;> simp [through]

private theorem through_steps (a b : Site) (ps : List Passage) (e : Role × Role) :
    e ∈ steps (through b a ps) ↔
    (∃ g ∈ (steps ([(a,a)] ++ ps ++ [(b,b)])).map (fun p => (p.1.2,p.2.1)), e ∈ gapEdges g) ∨
    (∃ p ∈ ps, e = (.site p.1, .site p.2)) := by
  induction ps generalizing a with
  | nil => simp [through, steps, gapEdges]
  | cons p ps ih =>
    obtain ⟨u,v⟩ := p
    specialize ih v
    obtain ⟨xs,h⟩ := through_head v b ps
    have project :
        (steps ([(a,a)] ++ (u,v) :: ps ++ [(b,b)])).map (fun p => (p.1.2,p.2.1)) =
        (a,u) :: (steps ([(v,v)] ++ ps ++ [(b,b)])).map (fun p => (p.1.2,p.2.1)) := by
      cases ps <;> simp [steps]
    have edge :
        steps (through b a ((u,v) :: ps)) =
        (.site a, .mid a u) :: (.mid a u, .site u) :: (.site u, .site v) ::
          steps (through b v ps) := by
      rw [through, h]
      rfl
    rw [project, edge]
    simp only [List.mem_cons, ih, or_and_right, exists_or, exists_eq_left]
    simp only [gapEdges, List.mem_cons, List.not_mem_nil, or_false]
    grind only

theorem c3 : ∀ f : Matrix, ∀ o ∈ f.occurrences, ∀ (l : Leg) (e : Role × Role),
  e ∈ steps (track f o l) ↔
    (∃ g ∈ legGaps f o l, e ∈ gapEdges g) ∨
    (∃ p ∈ ports f o l, e = (.site p.1, .site p.2)) := by
  intro f o _ l e
  exact through_steps _ _ _ _

end Lax512824Proofs.GeoRoles.DrawingReview
