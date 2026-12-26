import Lax512824Proofs.GeoRoles.WinReturnOrder
import Lax512824Proofs.GeoRoles.WinBox
import Lax512824Proofs.GeoRoles.WinMarker

/-!
Each passage takes the mover from one midpoint to the next without changing
the winner. The newly marked roles, including the next midpoint, belong
to this passage alone. Induction leaves the marker test at the final gap.
-/
namespace Lax512824Proofs.GeoRoles.WinnerReview
open Lax512824Proofs.GeoRoles.DrawingReview

private def belongsTo : Role → Site
  | .site t | .mid t _ => homeOf t

private theorem off_base {f : Matrix} {o : Occ} (ho : o ∈ f.occurrences)
    {p : Passage} (hp : p ∈ interior f o) (b : Base) :
    Site.base b ≠ labelOf p := by
  rcases interior_cases f o ho p hp with rfl | ⟨c,_,rfl | rfl⟩ <;> simp [labelOf, homeOf]

private def traversed (f : Matrix) (p : Passage) (u v : Site) (s : List Role) : Prop :=
  ∃ t : List Role, .mid p.2 v ∈ t ∧
    (∀ r, belongsTo r ≠ labelOf p → (r ∈ t ↔ r ∈ s)) ∧
    (wins f.diagram (.mid u p.1) s ↔ wins f.diagram (.mid p.2 v) t)

private theorem through_box (f : Matrix) (c : Box) (hc : c ∈ f.diagram.boxes)
    (l : Leg) (u v : Site) (s : List Role)
    (hi : (u, .box c (entry l)) ∈ f.diagram.links)
    (he : (.box c (exitPort l), v) ∈ f.diagram.links)
    (hx : .mid u (.box c (entry l)) ∈ s)
    (fresh : ∀ r ∈ s, belongsTo r ≠ .box c .m) :
    traversed f (.box c (entry l), .box c (exitPort l)) u v s := by
  have y : Role.mid (.box c (exitPort l)) v ∉ s := fun h => fresh _ h rfl
  have parts : ∀ i, xr c i ∉ s := fun i h => fresh _ h rfl
  have straight := (lemma3 f c hc l u v s hi he hx y parts).2.2
  refine ⟨_, List.mem_cons_self, ?_, straight⟩
  intro r hr
  simp only [atFork, List.cons_append, List.nil_append, List.mem_cons]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | h) <;> first | exact (hr rfl).elim | exact h
  · intro h
    simp [h]

private theorem through_bend (f : Matrix) (o : Occ) (u v : Site) (s : List Role)
    (hi : (u, .bend o) ∈ f.diagram.links) (he : (.bend o, v) ∈ f.diagram.links)
    (fresh : ∀ r ∈ s, belongsTo r ≠ .bend o) :
    traversed f (.bend o, .bend o) u v s := by
  have hb : Role.site (.bend o) ∉ s := fun h => fresh _ h rfl
  have hy : Role.mid (.bend o) v ∉ s := fun h => fresh _ h rfl
  refine ⟨.mid (.bend o) v :: .site (.bend o) :: s, List.mem_cons_self, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | rfl | h) <;> first | exact (hr rfl).elim | exact h
    · exact fun h => Or.inr (Or.inr h)
  · change wins f.diagram (.mid u (.bend o)) s ↔ _
    rw [mid_step f hi, bend_step f he]
    simp [hb, hy]

private theorem passage_step (f : Matrix) (o : Occ) (ho : o ∈ f.occurrences)
    (p : Passage) (hp : p ∈ interior f o) (u v : Site) (s : List Role)
    (hi : (u,p.1) ∈ f.diagram.links) (he : (p.2,v) ∈ f.diagram.links)
    (hx : .mid u p.1 ∈ s) (fresh : ∀ r ∈ s, belongsTo r ≠ labelOf p) :
    traversed f p u v s := by
  rcases interior_cases f o ho p hp with rfl | ⟨c,hc,rfl | rfl⟩
  · exact through_bend f o u v s hi he fresh
  · exact through_box f c hc .horizontal u v s hi he hx fresh
  · exact through_box f c hc .vertical u v s hi he hx fresh

private def next (o : Occ) : List Passage → Site
  | [] => .base (.marker o)
  | p :: _ => p.1

private def linked (f : Matrix) (o : Occ) (a : Passage) (xs : List Passage) : Prop :=
  ∀ e ∈ steps (a :: xs ++ [(.base (.marker o),.base (.marker o))]),
    (e.1.2,e.2.1) ∈ f.diagram.links

private theorem first_link {f : Matrix} {o : Occ} {a : Passage} {xs : List Passage}
    (h : linked f o a xs) : (a.2, next o xs) ∈ f.diagram.links := by
  cases xs with
  | nil => exact h (a,(.base (.marker o),.base (.marker o))) List.mem_cons_self
  | cons p ps => exact h (a,p) List.mem_cons_self

private theorem next_link {f : Matrix} {o : Occ} {a p : Passage} {xs : List Passage}
    (h : linked f o a (p :: xs)) : linked f o p xs :=
  fun e he => h e (List.mem_cons_of_mem _ he)

/-- The induction preserves all base marks and leaves each later passage unused. -/
private theorem follow (f : Matrix) (a : Nat → Bool) (o : Occ) (ho : o ∈ f.occurrences)
    (b : Passage) (xs : List Passage) (s : List Role)
    (hl : linked f o b xs) (hm : ∀ p ∈ xs, p ∈ interior f o)
    (hn : (xs.map labelOf).Nodup) (hx : .mid b.2 (next o xs) ∈ s)
    (fresh : ∀ p ∈ xs, ∀ r ∈ s, belongsTo r ≠ labelOf p)
    (base : ∀ k, br k ∈ s ↔ br k ∈ seenAtPick f a o) :
    wins f.diagram (.mid b.2 (next o xs)) s ↔ ¬ truth a o := by
  induction xs generalizing b s with
  | nil =>
    obtain ⟨marked, line⟩ := lemma2 f a o ho
    rw [mid_step f (first_link hl)]
    change br (.marker o) ∉ s ∧ ¬ wins f.diagram (br (.marker o)) (br (.marker o) :: s) ↔ _
    rw [base, marked]
    refine ⟨And.left, fun h => ⟨h,?_⟩⟩
    obtain ⟨length,forced⟩ := line h s base
    rw [forced_line _ (closed f) _ _ _ forced, length]
    omega
  | cons p ps ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp hn
    have hp := hm p List.mem_cons_self
    have tail := next_link hl
    obtain ⟨t,hy,same,eq⟩ := passage_step f o ho p hp b.2 (next o ps) s
      (first_link hl) (first_link tail) hx (fresh p List.mem_cons_self)
    refine eq.trans (ih p t tail (fun q hq => hm q (List.mem_cons_of_mem _ hq)) nd hy ?_ ?_)
    · intro q hq r hr e
      have h : belongsTo r ≠ labelOf p :=
        fun h => notin (List.mem_map.mpr ⟨q,hq,e.symm.trans h⟩)
      exact fresh q (List.mem_cons_of_mem _ hq) r ((same r h).mp hr) e
    · intro k
      exact (same (br k) (off_base ho hp k)).trans (base k)

/-- The mover at the first midpoint wins exactly when the selected literal is false. -/
theorem lemma4 : ∀ (f : Matrix) (a : Nat → Bool), ∀ o ∈ f.occurrences,
  ∃ v : Site, (.base (.pick o), v) ∈ f.diagram.links ∧
    let m := Role.mid (.base (.pick o)) v
    let s := seenAtPick f a o
    legal f.diagram (br (.pick o)) s m ∧
    (wins f.diagram m (m :: s) ↔ ¬ truth a o) := by
  intro f a o ho
  have hl : linked f o (.base (.pick o),.base (.pick o)) (interior f o) := by
    intro e he
    refine List.mem_flatMap.mpr ⟨o,ho,List.mem_map.mpr ⟨e,?_,rfl⟩⟩
    change e ∈ steps (passages f.order f.diagram.boxes o)
    rw [inside_return]
    exact he
  have hg := first_link hl
  refine ⟨next o (interior f o), hg, ⟨?_,?_⟩, ?_⟩
  · exact List.mem_append_right _ ((source_arc f hg _).mpr rfl)
  · simp [seenAtPick,br]
  · refine follow f a o ho _ _ _ hl (fun _ h => h)
      (interior_nodup f o ho) List.mem_cons_self ?_ ?_
    · intro p hp r hr
      rcases List.mem_cons.mp hr with rfl | h
      · exact off_base ho hp (.pick o)
      · obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
        exact off_base ho hp b
    · intro k
      simp [br]

end Lax512824Proofs.GeoRoles.WinnerReview
