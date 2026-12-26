import PAK.Winner
import PAK.PostDegreeCounts
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Exact degrees at the posts of the actual Arc Kayles graph

A surviving entrance has 32 incident tree edges. An exit has 30, even
at the start, because the omitted private entrance copies never touch an
exit. The absence of arcs into the start ensures every outgoing route has
a surviving entrance at its other end.
-/
namespace PAK.PostDegree
open Lax366914 PAK.Data PAK.Construction PAK.Core
open scoped Classical

variable (D : Geography.Input) (c : Fin D.n → Bool)

private def atSite {n : ℕ} (i : Fin n) (p : Mark) : Vertex n := limb i p.1 p.2

private theorem inj {n : ℕ} (i : Fin n) : Function.Injective (atSite i) := by
  intro x y e
  exact (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))).2

private theorem degree_sum (x : ↥(live D c)) (i : Fin D.n)
    (M : Finset Mark) (J : Finset (Fin D.n)) (post : Fin D.n → Vertex D.n)
    (hp : Function.Injective post) (different : ∀ m j, atSite i m ≠ post j)
    (inc : ∀ z : Vertex D.n, z ∈ live D c ∧ (graph D c).Adj x.val z ↔
      (∃ m ∈ M, atSite i m = z) ∨ (∃ j ∈ J, post j = z)) :
    (boardGraph D c).degree x = M.card + J.card := by
  have dis : Disjoint (M.image (atSite i)) (J.image post) := by
    apply Finset.disjoint_left.mpr
    intro z hm hj
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hj
    exact different m j eq.symm
  have neigh : ((boardGraph D c).neighborFinset x).image Subtype.val =
      M.image (atSite i) ∪ J.image post := by
    ext z
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image, Finset.mem_image, ← inc]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property, (SimpleGraph.mem_neighborFinset (boardGraph D c) x y).mp hy⟩
    · rintro ⟨hz,a⟩
      exact ⟨⟨z,hz⟩,(SimpleGraph.mem_neighborFinset (boardGraph D c) x ⟨z,hz⟩).mpr a,rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective ((boardGraph D c).neighborFinset x) Subtype.val_injective, neigh,
    Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ (inj i),
    Finset.card_image_of_injective _ hp]

theorem degree_A (i : Fin D.n) (p : A i ∈ live D c) :
    (boardGraph D c).degree ⟨A i,p⟩ = 32 + Geography.indegree D i := by
  have ns : i ≠ D.start := (Finset.mem_filter.mp p).2
  have hh := label_cases c i
  rw [← (counts hh).1, Geography.indegree]
  apply degree_sum D c _ i _ _ B (fun _ _ e => Sum.inl.inj (Sum.inr.inj e))
    (by intros; simp [atSite,limb,B])
  intro z
  constructor
  · rintro ⟨_,_,w|w⟩
    · cases w with
      | entrance _ k v lt x =>
        exact .inl ⟨(k,v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,x⟩,rfl⟩
    · cases w with
      | route j _ e => exact .inr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,rfl⟩
  · rintro (⟨⟨k,v⟩,hm,rfl⟩|⟨j,hj,rfl⟩)
    · obtain ⟨lt,x⟩ := (Finset.mem_filter.mp hm).2
      have hv := (mark_spec hh (valid_index hh k) (.inl x)).1
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ns,hv⟩,
        by simp [A,atSite,limb],.inl (.entrance i k v lt x)⟩
    · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,trivial⟩,
        by simp [A,B],.inr (.route j i (Finset.mem_filter.mp hj).2)⟩

theorem degree_B (hd : Subdivision.Degrees D) (i : Fin D.n) (p : B i ∈ live D c) :
    (boardGraph D c).degree ⟨B i,p⟩ = 30 + Geography.outdegree D i := by
  have hh := label_cases c i
  have ns (j) (a : D.arc i j) : j ≠ D.start := by
    rintro rfl
    have empty := Finset.card_eq_zero.mp hd.1
    have mem : i ∈ (Finset.univ.filter fun u => D.arc u D.start) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩
    rw [empty] at mem
    exact Finset.notMem_empty _ mem
  rw [← (counts hh).2, Geography.outdegree]
  apply degree_sum D c _ i _ _ A (fun _ _ e => Sum.inl.inj e)
    (by intros; simp [atSite,limb,A])
  intro z
  constructor
  · rintro ⟨_,_,w|w⟩
    · cases w with
      | exit _ k v mark => exact .inl ⟨(k,v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,mark⟩,rfl⟩
      | route _ j e => exact .inr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,rfl⟩
    · cases w
  · rintro (⟨⟨k,v⟩,hm,rfl⟩|⟨j,hj,rfl⟩)
    · have h := (Finset.mem_filter.mp hm).2
      have ge : 24 ≤ k.val := h.elim And.left (fun t => le_trans (by decide) t.1)
      have mark : (copy (lab c i) k).mark v.val :=
        h.elim (fun t => .inr t.2.2) (fun t => .inl t.2)
      have hv := (mark_spec hh (valid_index hh k) mark).1
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ge,hv⟩,
        by simp [B,atSite,limb],.inl (.exit i k v h)⟩
    · have a := (Finset.mem_filter.mp hj).2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ns j a⟩,
        by simp [B,A],.inl (.route i j a)⟩

theorem bound_A (hd : Subdivision.Degrees D) (i : Fin D.n) (p : A i ∈ live D c) :
    (boardGraph D c).degree ⟨A i,p⟩ ≤ 34 := by
  rw [degree_A]
  exact Nat.add_le_add_left (hd.2 i).1 32

theorem bound_B (hd : Subdivision.Degrees D) (i : Fin D.n) (p : B i ∈ live D c) :
    (boardGraph D c).degree ⟨B i,p⟩ ≤ 32 := by
  rw [degree_B D c hd]
  exact Nat.add_le_add_left (hd.2 i).2.1 30

theorem attained (hd : Subdivision.Degrees D) (i : Fin D.n) (h : Geography.indegree D i = 2) :
    34 ≤ (boardGraph D c).maxDegree := by
  have p : A i ∈ live D c := by
    have ne : i ≠ D.start := fun e => by rw [e,hd.1] at h; contradiction
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩
  have deg := (boardGraph D c).degree_le_maxDegree ⟨A i,p⟩
  rw [degree_A,h] at deg
  exact deg

end PAK.PostDegree
