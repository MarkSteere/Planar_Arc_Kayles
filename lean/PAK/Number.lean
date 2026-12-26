import PAK.Classes
import PAK.AssembleBase

/-! Transport the graph conditions and the game across any bijective
numbering of the live vertices. No unused positions are introduced. -/
namespace PAK.Target
open Lax783278.Encoding (Graph)
open Lax783278.ArcKayles Lax783278.Grundy Lax68.Planar SimpleGraph
open scoped Classical

variable {V W : Type} {m : ℕ}

/-- Vertex i of the numbered graph is the old vertex e i. -/
def number (G : SimpleGraph V) (e : Fin m ≃ V) : Graph :=
  ⟨m, G.comap e⟩

@[simp] theorem number_vertices (G : SimpleGraph V) (e : Fin m ≃ V) :
    (number G e).vertices = m := rfl

@[simp] theorem number_adj (G : SimpleGraph V) (e : Fin m ≃ V) (i j : Fin m) :
    (number G e).graph.Adj i j ↔ G.Adj (e i) (e j) := Iff.rfl

private theorem degenerate_via [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) {k : ℕ} (h : Degenerate H k) :
    Degenerate G k := by
  obtain ⟨r,inj,small⟩ := h
  refine ⟨r ∘ f,inj.comp f.injective,?_⟩
  intro v
  refine le_trans ?_ (small (f v))
  refine Finset.card_le_card_of_injOn f ?_ f.injective.injOn
  intro u hu
  obtain ⟨_,edge,lt⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.map_adj_iff.mpr edge,lt⟩

theorem degenerate_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (k : ℕ) : Degenerate G k ↔ Degenerate H k :=
  ⟨degenerate_via f.symm,degenerate_via f⟩

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) (e : Fin m ≃ V)

theorem number_value : value (number G e).graph Finset.univ = value G Finset.univ := by
  refine PAK.value_iso _ _ _ _ e (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ eq => e.injective eq) ?_ (fun _ _ _ _ => Iff.rfl)
  exact fun y _ => ⟨e.symm y, Finset.mem_univ _, e.apply_symm_apply y⟩

theorem number_winner :
    Winning (number G e).graph Finset.univ ↔ Winning G Finset.univ := by
  rw [PAK.winning_iff,PAK.winning_iff,number_value]

/-- A numbered output with the same simultaneous exact bounds, value and
winner as the graph on its original vertex type. -/
theorem number_exact (hc : G.Connected) (hp : IsPlanar G) (hb : G.IsBipartite)
    (hg : G.egirth = 10) (hd : G.maxDegree = 34)
    (h₂ : Degenerate G 2) (h₁ : ¬ Degenerate G 1) :
    Exact (number G e) ∧ value (number G e).graph Finset.univ = value G Finset.univ ∧
      (Winning (number G e).graph Finset.univ ↔ Winning G Finset.univ) := by
  let f : (number G e).graph ≃g G := Iso.comap e G
  have girth := f.egirth_eq.trans hg
  have degree := f.maxDegree_eq.trans hd
  have planar : IsPlanar (number G e).graph :=
    Geometry.planar_of_inclusion hp e e.injective (fun _ _ a => a)
  have bip : (number G e).graph.IsBipartite := Colorable.of_hom (Hom.comap e G) hb
  exact ⟨⟨⟨f.connected_iff.mpr hc,planar,bip,girth.ge,degree.le,
    (degenerate_iso f 2).mpr h₂⟩,girth,degree,fun h => h₁ ((degenerate_iso f 1).mp h)⟩,
      number_value G e,number_winner G e⟩

end PAK.Target
