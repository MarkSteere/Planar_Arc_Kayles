import PAK.SinkSource
import PAK.Rank

/-! Place the single possibly crowded entrance above every exit.
All other entrances come first and have at most one neighbor. -/
namespace PAK.Sink
open Lax366914.Geography PAK.Subdivision PAK.External
open scoped Classical

theorem ranked_of_exception (D : Input) (p : Fin D.n)
    (hi : ∀ i, i ≠ p → indegree D i ≤ 1) : Ranked (graph D) := by
  let r : Post D.n → ℕ := Sum.elim (fun i => if i = p then 2 * D.n else i.val)
    (fun j => D.n + j.val)
  refine ⟨r,?_,?_⟩
  · rintro (i|i) (j|j) eq <;> simp only [r, Sum.elim_inl, Sum.elim_inr] at eq ⊢
    all_goals try split_ifs at eq
    all_goals first | omega | simp [show i = j by omega]
  · rintro (i|i) (j|j) (k|k) e g l t <;> try exact False.elim e
    all_goals try exact False.elim g
    · have ne : i ≠ p := by
        intro ip
        simp [r,ip] at l
        omega
      exact congrArg Sum.inr (Finset.card_le_one.mp (hi i ne)
        j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
        k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩))
    · have late (q : Fin D.n) (h : r (.inr i) < r (.inl q)) : q = p := by
        by_contra ne
        simp [r,ne] at h
        omega
      exact congrArg Sum.inl ((late _ l).trans (late _ t).symm)

/-- This ranking needs only the old indegree bound. It works in particular
when v is the sink used for the game-value proof. -/
theorem ranked (D : Input) (v : Fin D.n) (hi : ∀ i, indegree D i ≤ 1) :
    Ranked (graph (extend D v)) := by
  apply ranked_of_exception _ (a D.n)
  intro j ne
  have tr : j = b D.n ∨ j = a D.n ∨ ∃ i, j = old i := by
    refine Fin.cases (.inl rfl) (fun k => .inr ?_) j
    exact Fin.cases (.inl rfl) (fun i => .inr ⟨i,rfl⟩) k
  rcases tr with rfl|eq|⟨i,rfl⟩
  · exact (new_degrees D v).2.1.le
  · exact (ne eq).elim
  · rw [indegree_old]
    exact hi i

end PAK.Sink
