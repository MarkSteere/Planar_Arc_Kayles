import PAK.Peel

/-! Every post of the core still has both its original neighbors.
At most one of the two posts of any source vertex can be in the core. -/
namespace PAK.External
open Lax366914.Geography PAK.Subdivision
open scoped Classical

abbrev cut (D : Input) (es : List (Edge D.n)) : Input where
  n := D.n
  start := D.start
  arc i j := D.arc i j ∧ (i,j) ∉ es

noncomputable abbrev active (D : Input) (es : List (Edge D.n)) :=
  core (graph (cut D es))

private theorem force {n : ℕ} (p : Fin n → Prop) (s : Fin n → Prop)
    (bound : (Finset.univ.filter p).card ≤ 2)
    (two : ∃ i j, i ≠ j ∧ p i ∧ p j ∧ s i ∧ s j) :
    (Finset.univ.filter p).card = 2 ∧ ∀ i, p i → s i := by
  obtain ⟨i,j,ne,a,b,c,d⟩ := two
  have sub : ({i,j} : Finset _) ⊆ Finset.univ.filter p := by
    intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl <;> assumption
  have eq := Finset.eq_of_subset_of_card_le sub (bound.trans_eq (Finset.card_pair ne).symm)
  refine ⟨(congrArg Finset.card eq.symm).trans (Finset.card_pair ne),?_⟩
  intro k pk
  have mem : k ∈ ({i,j} : Finset _) := by rw [eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,pk⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl <;> assumption

variable {D : Input} (hd : Degrees D) {es : List (Edge D.n)}
include hd

theorem entrance {v : Fin D.n} (h : Sum.inl v ∈ active D es) :
    indegree D v = 2 ∧ ∀ i, D.arc i v → Sum.inr i ∈ active D es ∧ (i,v) ∉ es := by
  apply force (fun i => D.arc i v) (fun i => Sum.inr i ∈ active D es ∧ (i,v) ∉ es) (hd.2 v).1
  obtain ⟨i,a,j,b,ne,f,g⟩ := thick_core _ _ h
  rcases i with i|i
  · exact False.elim f
  rcases j with j|j
  · exact False.elim g
  exact ⟨i,j,fun e => ne (congrArg Sum.inr e), f.1,g.1,⟨a,f.2⟩,b,g.2⟩

theorem exitPost {u : Fin D.n} (h : Sum.inr u ∈ active D es) :
    outdegree D u = 2 ∧ ∀ j, D.arc u j → Sum.inl j ∈ active D es ∧ (u,j) ∉ es := by
  apply force (D.arc u) (fun j => Sum.inl j ∈ active D es ∧ (u,j) ∉ es) (hd.2 u).2.1
  obtain ⟨i,a,j,b,ne,f,g⟩ := thick_core _ _ h
  rcases i with i|i
  · rcases j with j|j
    · exact ⟨i,j,fun e => ne (congrArg Sum.inl e),f.1,g.1,⟨a,f.2⟩,b,g.2⟩
    · exact False.elim g
  · exact False.elim f

theorem core_size (es : List (Edge D.n)) : (active D es).card ≤ D.n := by
  let site : Post D.n → Fin D.n := Sum.elim id id
  have excl (i : Fin D.n) (p : Sum.inl i ∈ active D es) (q : Sum.inr i ∈ active D es) : False := by
    have a := (entrance hd p).1
    have b := (exitPost hd q).1
    have t := (hd.2 i).2.2
    omega
  have inj : Set.InjOn site ↑(active D es) := by
    rintro (i|i) h (j|j) k e <;> change i = j at e <;> subst j
    · rfl
    · exact (excl i h k).elim
    · exact (excl i k h).elim
    · rfl
  simpa using Finset.card_le_card_of_injOn (t := Finset.univ) site (fun _ _ => Finset.mem_univ _) inj

end PAK.External
