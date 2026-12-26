import PAK.Subdivide
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connectivity and incidence for the prepared source

All old paths lift across a subdivision, and both new vertices are
connected to an old one. Each original vertex with a neighbor keeps a
neighbor. These conclusions hold for the entire list of subdivisions.
-/
namespace PAK.Subdivision
open Lax366914.Geography
open scoped Classical

variable (D : Input) (u v : Fin D.n)
local notation "H" => underlying (splitArc D u v)

private theorem left_edge : (H).Adj (old u) (a D.n) :=
  ⟨fun e => Fin.succ_ne_zero u (Fin.succ_inj.mp e), .inl (.inr (.inl ⟨rfl,rfl⟩))⟩

private theorem middle_edge : (H).Adj (a D.n) (b D.n) :=
  ⟨by simp [a,b], .inl (.inr (.inr (.inl ⟨rfl,rfl⟩)))⟩

private theorem right_edge : (H).Adj (b D.n) (old v) :=
  ⟨(Fin.succ_ne_zero v.succ).symm, .inl (.inr (.inr (.inr ⟨rfl,rfl⟩)))⟩

private theorem lift_edge {x y : Fin D.n} (h : (underlying D).Adj x y) :
    (H).Reachable (old x) (old y) := by
  have reach : (H).Reachable (old u) (old v) :=
    (left_edge D u v).reachable.trans
      ((middle_edge D u v).reachable.trans (right_edge D u v).reachable)
  have nn : old x ≠ old y := fun e => h.ne (by simpa [old] using e)
  rcases h.2 with e | e
  · by_cases r : x = u ∧ y = v
    · rw [r.1,r.2]; exact reach
    · exact SimpleGraph.Adj.reachable ⟨nn,.inl (.inl ⟨x,y,e,r,rfl,rfl⟩)⟩
  · by_cases r : y = u ∧ x = v
    · rw [r.1,r.2]; exact reach.symm
    · exact SimpleGraph.Adj.reachable ⟨nn,.inr (.inl ⟨y,x,e,r,rfl,rfl⟩)⟩

theorem splitArc_connected (conn : (underlying D).Connected) : (H).Connected := by
  have lifted (i : Fin D.n) : (H).Reachable (old u) (old i) := by
    have h := ((underlying D).reachable_iff_reflTransGen u i).mp (conn u i)
    induction h with
    | refl => exact .rfl
    | tail _ adj ih => exact ih.trans (lift_edge D u v adj)
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨old u, ?_⟩
  have ha := (left_edge D u v).reachable
  have hb := ha.trans (middle_edge D u v).reachable
  intro i
  refine Fin.cases hb (fun j => ?_) i
  exact Fin.cases ha lifted j

theorem splitList_connected (es : List (Edge D.n)) (conn : (underlying D).Connected) :
    (underlying (splitList D es)).Connected := by
  induction D, es using splitList.induct with
  | case1 D => rwa [splitList]
  | case2 D e rest ih =>
    rw [List.map_subtype (g := Prod.map (@old D.n) (@old D.n)) (fun _ _ => rfl),
      List.unattach_attach] at ih
    rw [splitList]
    exact ih (splitArc_connected _ _ _ conn)

theorem splitArc_incident (inc : ∀ x, ∃ y, (underlying D).Adj x y) :
    ∀ x, ∃ y, (H).Adj x y := by
  intro x
  refine Fin.cases ⟨_,(middle_edge D u v).symm⟩ (fun j => ?_) x
  refine Fin.cases ⟨_,middle_edge D u v⟩ (fun i => ?_) j
  change ∃ y, (H).Adj (old i) y
  by_cases iu : i = u
  · rw [iu]; exact ⟨_,left_edge D u v⟩
  by_cases iv : i = v
  · rw [iv]; exact ⟨_,(right_edge D u v).symm⟩
  obtain ⟨k,e⟩ := inc i
  refine ⟨old k,fun h => e.ne (by simpa [old] using h),?_⟩
  rcases e.2 with h|h
  · exact .inl (.inl ⟨i,k,h,fun g => iu g.1,rfl,rfl⟩)
  · exact .inr (.inl ⟨k,i,h,fun g => iv g.2,rfl,rfl⟩)

theorem splitList_incident (es : List (Edge D.n))
    (inc : ∀ x, ∃ y, (underlying D).Adj x y) :
    ∀ x, ∃ y, (underlying (splitList D es)).Adj x y := by
  induction D, es using splitList.induct with
  | case1 D => rwa [splitList]
  | case2 D e rest ih =>
    rw [List.map_subtype (g := Prod.map (@old D.n) (@old D.n)) (fun _ _ => rfl),
      List.unattach_attach] at ih
    rw [splitList]
    exact ih (splitArc_incident _ _ _ inc)

/-- Even a vertex whose post has no arcs has an incident source corridor
available when the source is connected and the start has an exit. -/
theorem incident_of_start (conn : (underlying D).Connected) (hb : ∃ c, Bipartition D c)
    (start : 1 ≤ outdegree D D.start) : ∀ x, ∃ y, (underlying D).Adj x y := by
  obtain ⟨c,col⟩ := hb
  obtain ⟨w,hw⟩ := Finset.card_pos.mp start
  have hw' := (Finset.mem_filter.mp hw).2
  have neq : D.start ≠ w := fun h => col D.start w hw' (congrArg c h)
  intro x
  by_cases h : x = D.start
  · subst x; exact ⟨w,neq,.inl hw'⟩
  exact (conn x D.start).nonempty_neighborSet_left h

end PAK.Subdivision
