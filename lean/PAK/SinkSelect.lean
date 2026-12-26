import PAK.SinkDefs

/-! With at most one entrance per vertex, a missing entrance at the start
forces a sink. Choosing one exit everywhere would give an injection from
the source vertices into themselves with the start omitted. -/
namespace PAK.Sink
open Lax366914.Geography
open scoped Classical

theorem exists_sink (D : Input) (hz : indegree D D.start = 0)
    (hi : ∀ i, indegree D i ≤ 1) : ∃ v, outdegree D v = 0 := by
  by_contra none
  have next (i : Fin D.n) : ∃ j, D.arc i j := by
    have p : 0 < outdegree D i := Nat.pos_of_ne_zero fun h => none ⟨i,h⟩
    obtain ⟨j,hj⟩ := Finset.card_pos.mp p
    exact ⟨j,(Finset.mem_filter.mp hj).2⟩
  choose f hf using next
  have inj : Function.Injective f := by
    intro i j eq
    exact Finset.card_le_one.mp (hi (f j))
      i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ hf i⟩)
      j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf j⟩)
  obtain ⟨i,si⟩ := Finite.surjective_of_injective inj D.start
  have pos : 0 < indegree D D.start := Finset.card_pos.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,si ▸ hf i⟩⟩
  exact Nat.ne_of_gt pos hz

end PAK.Sink
