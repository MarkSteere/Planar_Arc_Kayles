import PAK.RankForest
/-! The core is the union of all finite sets in which each vertex has
two distinct neighbors. Peeling outside this core gives a deletion order. -/
namespace PAK.External
open scoped Classical
variable {V : Type} (G : SimpleGraph V)

def Thick (s : Finset V) : Prop :=
  ∀ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, y ≠ z ∧ G.Adj x y ∧ G.Adj x z

variable [Fintype V]
noncomputable def core : Finset V :=
  Finset.univ.filter fun x => ∃ s, x ∈ s ∧ Thick G s

theorem mem_core {x : V} : x ∈ core G ↔ ∃ s, x ∈ s ∧ Thick G s :=
  by simp [core]

theorem thick_core : Thick G (core G) := by
  intro x hx
  obtain ⟨s,m,hs⟩ := (mem_core G).mp hx
  obtain ⟨y,hy,z,hz,ne,a,b⟩ := hs _ m
  exact ⟨y,(mem_core G).mpr ⟨s,hy,hs⟩,z,(mem_core G).mpr ⟨s,hz,hs⟩,ne,a,b⟩

theorem core_subset {H : SimpleGraph V} (h : H ≤ G) : core H ⊆ core G := by
  intro x hx
  refine (mem_core G).mpr ⟨core H,hx,?_⟩
  intro v hv
  obtain ⟨y,hy,z,hz,ne,a,b⟩ := thick_core H v hv
  exact ⟨y,hy,z,hz,ne,h a,h b⟩

private theorem peel (h : core G = ∅) (s : Finset V) :
    ∃ r : V → ℕ, Set.InjOn r ↑s ∧
      ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, G.Adj x y → G.Adj x z → r x < r y → r x < r z → y = z := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨p,hp⟩
    · exact ⟨fun _ => 0,by simp,by simp⟩
    have thin : ¬ Thick G s := fun hs => by
      have hx := (mem_core G (x := p)).mpr ⟨s,hp,hs⟩
      rw [h] at hx
      exact Finset.notMem_empty _ hx
    unfold Thick at thin
    push Not at thin
    obtain ⟨w,hw,unique⟩ := thin
    obtain ⟨r,inj,small⟩ := ih (s.erase w) (Finset.erase_ssubset hw)
    let t (x : V) := if x = w then 0 else r x + 1
    refine ⟨t,?_,?_⟩
    · intro x hx y hy eq
      by_cases ex : x = w
      · by_cases ey : y = w
        · exact ex.trans ey.symm
        · simp [t,ex,ey] at eq
      by_cases ey : y = w
      · simp [t,ex,ey] at eq
      exact inj (Finset.mem_erase.mpr ⟨ex,hx⟩) (Finset.mem_erase.mpr ⟨ey,hy⟩)
        (by simpa [t,ex,ey] using eq)
    · intro x hx y hy z hz a b l u
      by_cases ex : x = w
      · subst x
        by_contra ne
        exact unique y hy z hz ne a b
      have ey : y ≠ w := by intro e; simp [t,e] at l
      have ez : z ≠ w := by intro e; simp [t,e] at u
      exact small x (Finset.mem_erase.mpr ⟨ex,hx⟩)
        y (Finset.mem_erase.mpr ⟨ey,hy⟩) z (Finset.mem_erase.mpr ⟨ez,hz⟩)
        a b (by simpa [t,ex,ey] using l) (by simpa [t,ex,ez] using u)

theorem ranked_of_empty (h : core G = ∅) : Ranked G := by
  obtain ⟨r,inj,small⟩ := peel G h Finset.univ
  exact ⟨r,fun _ _ e => inj (Finset.mem_univ _) (Finset.mem_univ _) e,
    fun x y z => small x (Finset.mem_univ _) y (Finset.mem_univ _) z (Finset.mem_univ _)⟩

end PAK.External
