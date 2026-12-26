import PAK.LimbDegree
import PAK.PostDegree

namespace PAK.Core
open Lax366914 PAK.Construction
open scoped Classical
variable (D : Geography.Input) (c : Fin D.n → Bool)

theorem board_degree (hd : Subdivision.Degrees D) : (boardGraph D c).maxDegree ≤ 34 := by
  apply (boardGraph D c).maxDegree_le_of_forall_degree_le 34
  rintro ⟨(i|i|⟨i,k,v⟩),hv⟩
  · exact PostDegree.bound_A D c hd i hv
  · exact (PostDegree.bound_B D c hd i hv).trans (by decide)
  · exact (limb_degree D c i k v hv).trans (by decide)

theorem board_degree_eq (hd : Subdivision.Degrees D) (h : ∃ i, Geography.indegree D i = 2) :
    (boardGraph D c).maxDegree = 34 := by
  obtain ⟨i,hi⟩ := h
  exact Nat.le_antisymm (board_degree D c hd) (PostDegree.attained D c hd i hi)

end PAK.Core
