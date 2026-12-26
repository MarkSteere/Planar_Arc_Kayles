import Lax512824Proofs.GeoRoles.Ranks

/-!
At most one box belongs to each rank on a fixed leg. Thus increasing
or decreasing scans order the port pairs strictly by that rank.
-/
namespace Lax512824Proofs.GeoRoles.DrawingReview

def legRank (r : Order) (l : Leg) (p : Passage) : Nat :=
  match p.1 with
  | .box c _ => match l with
    | .horizontal => rightRank r c.vert
    | .vertical => leftRank r c.horiz
  | _ => 0

def precedes (forward : Bool) (i j : Nat) : Prop :=
  if forward then i < j else j < i

private theorem scan_order (r : Order) (forward : Bool) (cs : List Box)
    (key : Box → Nat) (entry exit : Part) (k : Passage → Nat)
    (hk : ∀ c, k (.box c entry, .box c exit) = key c)
    (hc : cs.Nodup)
    (inj : ∀ c ∈ cs, ∀ d ∈ cs, key c = key d → c = d) :
    (orderedLeg r forward cs key entry exit).Pairwise
      (fun p q => precedes forward (k p) (k q)) := by
  have hs : (if forward then List.range r.length else
      (List.range r.length).reverse).Pairwise (precedes forward) := by
    cases forward
    · exact List.pairwise_reverse.mpr List.pairwise_lt_range
    · exact List.pairwise_lt_range
  unfold orderedLeg
  refine List.pairwise_flatMap.mpr ⟨?_, hs.imp ?_⟩
  · intro i _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (hc.filter (fun c => key c == i))
    intro c d hc hd ne
    obtain ⟨hc,eqc⟩ := List.mem_filter.mp hc
    obtain ⟨hd,eqd⟩ := List.mem_filter.mp hd
    exact (ne (inj c hc d hd ((eq_of_beq eqc).trans (eq_of_beq eqd).symm))).elim
  · intro i j lt x hx y hy
    obtain ⟨c, hci, rfl⟩ := List.mem_map.mp hx
    obtain ⟨d, hdj, rfl⟩ := List.mem_map.mp hy
    rw [hk, hk, eq_of_beq (List.mem_filter.mp hci).2, eq_of_beq (List.mem_filter.mp hdj).2]
    exact lt

theorem port_order (f : Matrix) (o : Occ) (l : Leg) :
    (ports f o l).Pairwise (fun p q =>
      precedes (increasing f.order o) (legRank f.order l p) (legRank f.order l q)) := by
  have h : f.diagram.boxes.Nodup := crossings_nodup f.order f.occurrences_nodup
  cases l <;> unfold ports <;>
    refine scan_order _ _ _ _ _ _ _ (fun _ => rfl) (nd_filter h) ?_
  · rintro ⟨v,c⟩ hc ⟨w,d⟩ hd e
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hc
    obtain ⟨h₃,h₄⟩ := List.mem_filter.mp hd
    have eq : c = d := (eq_of_beq h₂).trans (eq_of_beq h₄).symm
    have eq' : v = w := by
      apply Classical.byContradiction
      intro nh
      have hn := a2 f v ((box_iff f v c).mp h₁).1 w ((box_iff f w d).mp h₃).1 nh
      exact (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [show rightRank f.order v = rightRank f.order w from e])
    rw [eq,eq']
  · rintro ⟨c,v⟩ hc ⟨d,w⟩ hd e
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hc
    obtain ⟨h₃,h₄⟩ := List.mem_filter.mp hd
    have eq : c = d := (eq_of_beq h₂).trans (eq_of_beq h₄).symm
    have eq' : v = w := by
      apply Classical.byContradiction
      intro nh
      have hn := a2 f v ((box_iff f c v).mp h₁).2.1 w ((box_iff f d w).mp h₃).2.1 nh
      exact (List.nodup_cons.mp hn).1 (by simp [show leftRank f.order v = leftRank f.order w from e])
    rw [eq,eq']

end Lax512824Proofs.GeoRoles.DrawingReview
