import PAK.CorridorStep

/-!
# Simultaneous expansion along all old edges

An ordered pair schedules its underlying edge. A repeated edge and a
non-edge have no effect. When a new edge is processed its two additional
vertices and all incident edges are inserted at once, leaving earlier
vertices in place. Both endpoints of every temporary base remain present.
-/
namespace PAK.Geometry
open Lax68.Planar Lax68.StraightLineDrawings
open scoped Classical

namespace CorridorStep
variable {V W : Type*} {G : SimpleGraph V}

/-- Restrict a drawing along an injective edge-preserving map. -/
private theorem restrict {H : SimpleGraph W} (h : IsPlanar H) (f : V → W)
    (fi : Function.Injective f) (map : ∀ {u v}, G.Adj u v → H.Adj (f u) (f v)) :
    IsPlanar G := by
  obtain ⟨d⟩ := h
  refine ⟨⟨d.point ∘ f,d.injective.comp fi,?_,?_⟩⟩
  · exact fun e h₁ h₂ => d.noVertexOnEdge (map e) (fun a => h₁ (fi a)) (fun a => h₂ (fi a))
  · intro a b c d' e e' sep
    apply d.disjointEdges (map e) (map e')
    simp only [Set.disjoint_left,Set.mem_insert_iff,Set.mem_singleton_iff] at sep ⊢
    rintro z (rfl|rfl) (t|t)
    · exact sep (.inl rfl) (.inl (fi t))
    · exact sep (.inl rfl) (.inr (fi t))
    · exact sep (.inr rfl) (.inl (fi t))
    · exact sep (.inr rfl) (.inr (fi t))

def live (s : Finset (V × V)) : Hub G → Prop
  | .inl _ => True
  | .inr e => e.val ∈ s ∨ e.val.swap ∈ s

private def original : {z : Hub G // live ∅ z} → V
  | ⟨.inl a,_⟩ => a
  | ⟨.inr e,h⟩ => False.elim (by simp [live] at h)

variable (mode : V → V → Bool)

private theorem start (p : IsPlanar G) :
    IsPlanar (part (enlarged G mode) (live ∅)) := by
  apply restrict p original
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    cases x <;> cases y
    · exact Subtype.ext (congrArg Sum.inl h)
    all_goals simp [live] at hx hy
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ e
    cases x <;> cases y
    · change (enlarged G mode).Adj (.inl _) (.inl _) at e
      rcases e.2 with h|h
      · cases h with | base h => exact h
      · cases h with | base h => exact h.symm
    all_goals simp [live] at hx hy

private theorem near (sym : ∀ a b, mode a b = mode b a) {a b : V} (h : G.Adj a b)
    (z : Hub G) (e : (enlarged G mode).Adj (tip h) z) :
    z = .inl a ∨ (mode a b = false ∧ z = .inl b) ∨
      (mode a b = true ∧ z = tip h.symm) := by
  rcases e.2 with w|w
  · cases w with
    | across _ m => exact .inr (.inr ⟨m,rfl⟩)
  · cases w with
    | own => exact .inl rfl
    | other _ m => exact .inr (.inl ⟨m,rfl⟩)
    | across _ m => exact .inr (.inr ⟨(sym _ _).trans m,rfl⟩)

private theorem change {a b : V} (h : G.Adj a b) (s : Finset (V × V)) (z : Hub G) :
    live (insert (a,b) s) z ↔ live s z ∨ z = tip h ∨ z = tip h.symm := by
  rcases z with v|⟨⟨u,v⟩,e⟩
  · simp [live]
  · change live _ (tip e) ↔ live _ (tip e) ∨ tip e = tip h ∨ tip e = tip h.symm
    simp only [tip_eq]
    simp only [tip,live,Finset.mem_insert,Prod.swap_prod_mk,Prod.mk.injEq]
    tauto

private theorem ignore {a b : V} (h : ¬ G.Adj a b) (s : Finset (V × V)) :
    @live _ G (insert (a,b) s) = live s := by
  funext z
  apply propext
  rcases z with v|⟨⟨u,v⟩,e⟩
  · exact Iff.rfl
  · have n : (u,v) ≠ (a,b) := by rintro eq; cases eq; exact h e
    have n' : (v,u) ≠ (a,b) := by rintro eq; cases eq; exact h e.symm
    simp [live, n, n']

theorem all [Finite V] (sym : ∀ a b, mode a b = mode b a) (p : IsPlanar G)
    (s : Finset (V × V)) : IsPlanar (part (enlarged G mode) (live s)) := by
  induction s using Finset.induction_on with
  | empty => exact start mode p
  | @insert e s fresh ih =>
    rcases e with ⟨a,b⟩
    by_cases h : G.Adj a b
    · by_cases dup : (b,a) ∈ s
      · have same : @live _ G (insert (a,b) s) = live s := by
          funext z
          apply propext
          rw [change h]
          exact ⟨fun hz => hz.elim id (by
            rintro (rfl|rfl)
            · exact .inr dup
            · exact .inl dup), Or.inl⟩
        rwa [same]
      · have base : (enlarged G mode).Adj (.inl a) (.inl b) :=
          ⟨fun eq => h.ne (Sum.inl.inj eq),.inl (.base h)⟩
        apply grow_pair (mode a b) ih base trivial trivial _ _ _ (change h s)
        · exact near mode sym h
        · rw [sym a b]
          exact near mode sym h.symm
        · exact fun f => f.elim fresh dup
        · exact fun f => f.elim dup fresh
        · exact fun e => h.ne (tip_eq.mp e).1
    · rwa [ignore h]

end CorridorStep

/-- Expand every edge of a finite planar graph, using the same pattern at
the two orientations. This includes any mixture of the two corridor types. -/
theorem expand_planar {V : Type*} [Finite V] (G : SimpleGraph V) (mode : V → V → Bool)
    (sym : ∀ u v, mode u v = mode v u) (h : IsPlanar G) : IsPlanar (enlarged G mode) := by
  let _ := Fintype.ofFinite (V × V)
  have prev := CorridorStep.all mode sym h Finset.univ
  have incl (z : Hub G) : CorridorStep.live Finset.univ z := by
    cases z <;> simp [CorridorStep.live]
  exact CorridorStep.restrict prev (fun z => ⟨z,incl z⟩)
    (fun _ _ e => congrArg Subtype.val e) (fun e => e)

end PAK.Geometry
