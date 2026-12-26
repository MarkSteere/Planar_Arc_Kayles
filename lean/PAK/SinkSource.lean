import PAK.SinkDefs

/-! Source degrees and coloring for the optional sink extension. -/
namespace PAK.Sink
open Lax366914.Geography PAK.Subdivision
open scoped Classical

section
variable {n : ℕ}

lemma inj_old {x y : Fin n} : old x = old y ↔ x = y := by simp [old]
lemma old_a (x : Fin n) : old x ≠ a n := fun h => Fin.succ_ne_zero x (Fin.succ_inj.mp h)
lemma old_b (x : Fin n) : old x ≠ b n := by simp [old,b]
lemma a_old (x : Fin n) : a n ≠ old x := (old_a x).symm
lemma b_old (x : Fin n) : b n ≠ old x := (old_b x).symm
lemma ab (n : ℕ) : a n ≠ b n := by simp [a,b]
lemma ba (n : ℕ) : b n ≠ a n := (ab n).symm

end
attribute [local simp] inj_old old_a old_b a_old b_old ab ba

variable (D : Input) (v : Fin D.n)
local notation "E" => extend D v

theorem no_exits (hs : outdegree D v = 0) (z : Fin D.n) : ¬ D.arc v z := by
  have h : Finset.univ.filter (D.arc v) = ∅ := Finset.card_eq_zero.mp hs
  intro hv
  have mem : z ∈ Finset.univ.filter (D.arc v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
  rw [h] at mem
  exact Finset.notMem_empty _ mem

theorem arc_old (x : Fin D.n) (j : Fin (D.n+2)) :
    (E).arc (old x) j ↔ (∃ y, D.arc x y ∧ j = old y) ∨ (x = v ∧ j = a D.n) := by
  simp

theorem arc_sink (hs : outdegree D v = 0) (j : Fin (D.n+2)) :
    (E).arc (old v) j ↔ j = a D.n := by
  rw [arc_old]
  simp [no_exits _ _ hs]

theorem arc_a (j : Fin (D.n+2)) : (E).arc (a D.n) j ↔ j = b D.n := by simp
theorem arc_b (j : Fin (D.n+2)) : (E).arc (b D.n) j ↔ j = a D.n := by simp

private theorem count_old {n : ℕ} (P : Fin n → Prop) (Q : Fin (n+2) → Prop)
    (hq : ∀ j, Q j ↔ ∃ i, P i ∧ j = old i) :
    (Finset.univ.filter Q).card = (Finset.univ.filter P).card := by
  have eq : Finset.univ.filter Q = (Finset.univ.filter P).image old := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hq, Finset.mem_image]
    exact ⟨fun ⟨i,hi,e⟩ => ⟨i,hi,e.symm⟩, fun ⟨i,hi,e⟩ => ⟨i,hi,e.symm⟩⟩
  rw [eq, Finset.card_image_of_injective _ (fun _ _ h => inj_old.mp h)]

theorem indegree_old (x : Fin D.n) : indegree (E) (old x) = indegree D x := by
  unfold indegree
  apply count_old
  intro j
  simp

theorem outdegree_old {x : Fin D.n} (ne : x ≠ v) :
    outdegree (E) (old x) = outdegree D x := by
  unfold outdegree
  apply count_old
  intro j
  rw [arc_old]
  simp [ne]

private theorem count_one {m : ℕ} (P : Fin m → Prop) (z : Fin m)
    (h : ∀ i, P i ↔ i = z) : (Finset.univ.filter P).card = 1 := by
  have eq : Finset.univ.filter P = {z} := by ext i; simp [h]
  rw [eq, Finset.card_singleton]

theorem outdegree_sink (hs : outdegree D v = 0) :
    outdegree (E) (old v) = 1 := count_one _ _ (arc_sink D v hs)

private theorem count_two {m : ℕ} (P : Fin m → Prop) (x y : Fin m)
    (ne : x ≠ y) (h : ∀ i, P i ↔ i = x ∨ i = y) :
    (Finset.univ.filter P).card = 2 := by
  have eq : Finset.univ.filter P = {x,y} := by ext i; simp [h]
  rw [eq, Finset.card_insert_of_notMem (by simp [ne]), Finset.card_singleton]

theorem indegree_two : indegree (E) (a D.n) = 2 := by
  unfold indegree
  apply count_two _ (old v) (b D.n) (old_b v)
  intro i
  simp

theorem new_degrees :
    outdegree (E) (a D.n) = 1 ∧ indegree (E) (b D.n) = 1 ∧ outdegree (E) (b D.n) = 1 := by
  unfold indegree outdegree
  refine ⟨count_one _ _ (arc_a D v), count_one _ (a D.n) ?_, count_one _ _ (arc_b D v)⟩
  intro j
  simp

theorem degrees (hd : Degrees D) (hs : outdegree D v = 0) : Degrees (E) := by
  refine ⟨(indegree_old D v D.start).trans hd.1,?_⟩
  intro j
  obtain ⟨oa,ib,ob⟩ := new_degrees D v
  have cases : j = b D.n ∨ j = a D.n ∨ ∃ w : Fin D.n, j = old w := by
    refine Fin.cases (.inl rfl) (fun k => .inr ?_) j
    exact Fin.cases (.inl rfl) (fun w => .inr ⟨w,rfl⟩) k
  rcases cases with rfl|rfl|⟨w,rfl⟩
  · rw [ib,ob]; decide
  · rw [indegree_two,oa]; decide
  · rw [indegree_old]
    by_cases eq : w = v
    · subst w
      rw [outdegree_sink D v hs]
      have := (hd.2 v).1
      omega
    · rw [outdegree_old D v eq]
      exact hd.2 w

def colors (c : Fin D.n → Bool) : Fin (D.n+2) → Bool :=
  Fin.cases (c v) (Fin.cases (!(c v)) c)

theorem bipartition (c : Fin D.n → Bool) (hc : Bipartition D c) :
    Bipartition (E) (colors D v c) := by
  intro i j h
  have ne : c v ≠ !(c v) := by simp
  rcases h with ⟨x,y,hxy,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hc x y hxy
  · exact ne
  · exact ne.symm
  · exact ne

end PAK.Sink
