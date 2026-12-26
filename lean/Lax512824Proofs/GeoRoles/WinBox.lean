import Lax512824Proofs.GeoRoles.WinBoxArcs

/-! Each deviation allows a reply whose only continuation is marked.
In the absence of a deviation the two choices behave like forced moves. -/
namespace Lax512824Proofs.GeoRoles.WinnerReview
open Lax512824Proofs.GeoRoles.DrawingReview

private theorem last_reply (f : Matrix) {x y z : Role} {s : List Role}
    (arc : (x,y) ∈ f.diagram.arcs) (hy : y ∉ s)
    (out : ∀ t, (y,t) ∈ f.diagram.arcs ↔ t = z) (hz : z ∈ s) :
    finalReply f.diagram x y s := by
  refine ⟨⟨arc,hy⟩,?_⟩
  rw [forced]
  rintro t ⟨ht, hn⟩
  exact hn ((out t).mp ht ▸ List.mem_cons_of_mem _ hz)

private theorem wrong_reply (f : Matrix) {c : Box} (hc : c ∈ f.diagram.boxes)
    (l : Leg) (s : List Role) (hs : ∀ i, xr c i ∉ s) :
    finalReply f.diagram (xr c (exitPort (other l))) (xr c (spur (other l)))
      (xr c (exitPort (other l)) :: atFork c l s) := by
  have fresh : ∀ i, Role.site (.box c i) ∉ s := hs
  refine last_reply f ?_ ?_ (spur_arcs f hc (other l)) ?_
  · rw [box_out f hc]
    exact Or.inl ⟨spur (other l), by cases l <;> decide, rfl⟩
  · cases l <;> simp [atFork, other, exitPort, spur, entry, xr, fresh]
  · cases l <;> simp [atFork, other]

private theorem detour_reply (f : Matrix) {c : Box} (hc : c ∈ f.diagram.boxes)
    (l : Leg) (s : List Role) (hs : ∀ i, xr c i ∉ s) :
    finalReply f.diagram (xr c (spur l)) (xr c (entry (other l)))
      (xr c (spur l) :: xr c (exitPort l) :: atFork c l s) := by
  have fresh : ∀ i, Role.site (.box c i) ∉ s := hs
  refine last_reply f ((spur_arcs f hc l _).mpr rfl) ?_ (entry_arcs f hc (other l)) ?_
  · cases l <;> simp [atFork, other, exitPort, spur, entry, xr, fresh]
  · simp [atFork]

private theorem two_exits (f : Matrix) {x y z r : Role} {s : List Role}
    (out : ∀ t, (x,t) ∈ f.diagram.arcs ↔ t = y ∨ t = z)
    (hy : y ∉ s) (reply : finalReply f.diagram z r (z :: s)) :
    wins f.diagram x s ↔ ¬ wins f.diagram y (y :: s) := by
  have hz : wins f.diagram z (z :: s) := by
    apply (wins_iff f _ _).mpr
    refine ⟨r,reply.1,?_⟩
    rw [forced_line _ (closed f) _ _ _ reply.2]
    decide
  rw [wins_iff]
  constructor
  · rintro ⟨t,ht,h⟩
    rcases (out t).mp ht.1 with rfl | rfl
    · exact h
    · exact (h hz).elim
  · intro h
    exact ⟨y, ⟨(out y).mpr (.inl rfl),hy⟩, h⟩

private theorem to_fork (f : Matrix) {c : Box} (hc : c ∈ f.diagram.boxes)
    (l : Leg) (u : Site) (s : List Role)
    (hg : (u, .box c (entry l)) ∈ f.diagram.links) (hs : ∀ i, xr c i ∉ s) :
    wins f.diagram (.mid u (.box c (entry l))) s ↔ wins f.diagram (xr c .d) (atFork c l s) := by
  have fresh : ∀ i, Role.site (.box c i) ∉ s := hs
  rw [mid_step f hg, only_step f (entry_arcs f hc l), only_step f (merge_arcs f hc),
    only_step f (center_arcs f hc)]
  cases l <;> simp [atFork, entry, xr, fresh]

/-- After a wrong turn or a detour, the opponent can win in one move.
On an uninterrupted return the same player moves at both midpoints flanking the box. -/
theorem lemma3 : ∀ (f : Matrix) (c : Box), c ∈ f.diagram.boxes →
  ∀ (l : Leg) (u v : Site) (s : List Role),
  (u, .box c (entry l)) ∈ f.diagram.links →
  (.box c (exitPort l), v) ∈ f.diagram.links →
  let g := f.diagram
  let x := Role.mid u (.box c (entry l))
  let y := Role.mid (.box c (exitPort l)) v
  let k := atFork c l s
  let straight := xr c (exitPort l)
  let wrong := xr c (exitPort (other l))
  let detour := xr c (spur l)
  x ∈ s → y ∉ s → (∀ i, xr c i ∉ s) →
    finalReply g wrong (xr c (spur (other l))) (wrong :: k) ∧
    finalReply g detour (xr c (entry (other l))) (detour :: straight :: k) ∧
    (wins g x s ↔ wins g y (y :: straight :: k)) := by
  intro f c hc l u v s hin hout g x y k straight wrong detour _ hy hs
  have hw := wrong_reply f hc l s hs
  have hd := detour_reply f hc l s hs
  have fresh : ∀ i, Role.site (.box c i) ∉ s := hs
  have hstraight : straight ∉ k := by
    cases l <;> simp [straight, k, atFork, exitPort, entry, xr, fresh]
  have hmid : y ∉ straight :: k := by
    simp [straight, k, atFork, xr, y] at hy ⊢
    exact hy
  refine ⟨hw,hd,?_⟩
  change wins f.diagram (.mid u (.box c (entry l))) s ↔ _
  rw [to_fork f hc l u s hin hs, two_exits f (fork_arcs f hc l) hstraight hw,
    two_exits f (port_arcs f hc l hout) hmid hd]
  exact Classical.not_not

end Lax512824Proofs.GeoRoles.WinnerReview
