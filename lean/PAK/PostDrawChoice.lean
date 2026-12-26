import PAK.AssembleBase

/-!
# Choosing the post assigned to each tip

The exit is assigned to a tip whenever it has at most one outgoing arc.
Otherwise the entrance has at most one incoming arc and is assigned to a
tip. A post with no arcs uses the spare tip of any incident corridor.
-/
namespace PAK.Geometry.Placement
open Lax366914 Geography
open scoped Classical

variable (D : Input)

/-- The exit moves to a tip precisely in this case. -/
def exitLone (u : Fin D.n) := outdegree D u ≤ 1

def needed (u v : Fin D.n) : Prop :=
  if exitLone D u then D.arc u v else D.arc v u

/-- A tip-to-tip route requires different choices of the lone post at
the two ends. With equal choices, routes use one tip and one center. -/
noncomputable def mode (u v : Fin D.n) : Bool :=
  if (exitLone D u ↔ exitLone D v) then false else true

theorem mode_sym (u v : Fin D.n) : mode D u v = mode D v u := by
  unfold mode
  by_cases e : exitLone D u ↔ exitLone D v
  · rw [if_pos e,if_pos e.symm]
  · rw [if_neg e,if_neg (fun p => e p.symm)]

variable {D}

private theorem card_unique {n : ℕ} {p : Fin n → Prop} [DecidablePred p]
    (h : (Finset.univ.filter p).card ≤ 1) {x y : Fin n} (a : p x) (b : p y) : x = y :=
  Finset.card_le_one.mp h x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)
    y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩)

theorem needed_unique (hd : Subdivision.Degrees D) {u v w : Fin D.n}
    (hv : needed D u v) (hw : needed D u w) : v = w := by
  unfold needed at hv hw
  by_cases lone : exitLone D u
  · rw [if_pos lone] at hv hw
    exact card_unique (p := D.arc u) lone hv hw
  · rw [if_neg lone] at hv hw
    have low : indegree D u ≤ 1 := by
      unfold exitLone at lone
      have bound := (hd.2 u).2.2
      omega
    exact card_unique (p := fun j => D.arc j u) low hv hw

theorem choose_tip (hd : Subdivision.Degrees D) (hb : ∃ c, Bipartition D c) :
    ∃ f : Fin D.n → Fin D.n,
      (∀ u, (∃ v, (underlying D).Adj u v) → (underlying D).Adj u (f u)) ∧
      (∀ u v, needed D u v → f u = v) := by
  obtain ⟨c,hc⟩ := hb
  have aux (u : Fin D.n) : ∃ v,
      ((∃ w, (underlying D).Adj u w) → (underlying D).Adj u v) ∧ ∀ w, needed D u w → v = w := by
    by_cases h : ∃ v, needed D u v
    · obtain ⟨v,hv⟩ := h
      refine ⟨v,?_,fun w hw => needed_unique hd hv hw⟩
      intro _
      unfold needed at hv
      split at hv
      · exact ⟨fun h => hc u v hv (congrArg c h),.inl hv⟩
      · exact ⟨fun h => hc v u hv (congrArg c h.symm),.inr hv⟩
    · by_cases q : ∃ v, (underlying D).Adj u v
      · obtain ⟨v,e⟩ := q
        exact ⟨v,fun _ => e,fun w hw => (h ⟨w,hw⟩).elim⟩
      · exact ⟨u,fun t => (q t).elim,fun w hw => (h ⟨w,hw⟩).elim⟩
  choose f hf using aux
  exact ⟨f,fun u => (hf u).1,fun u => (hf u).2⟩

end PAK.Geometry.Placement
