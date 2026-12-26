import PAK.GirthUpper
import PAK.RankForest
import PAK.Rows

/-! The deletion order of page 10. Give every vertex in a tree a lower
rank than its parent, then use the external ranking for the posts. -/
namespace PAK.Target
open scoped Classical

/-- A deletion order with at most k later neighbors at each vertex. -/
def Degenerate {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ rank : V → ℕ, Function.Injective rank ∧
    ∀ v : V, (Finset.univ.filter fun u => G.Adj v u ∧ rank v < rank u).card ≤ k

theorem ranked {V : Type} [Fintype V] {G : SimpleGraph V} (h : Degenerate G 1) :
    External.Ranked G := by
  obtain ⟨r,hi,one⟩ := h
  refine ⟨r,hi,fun x y z a b u v => Finset.card_le_one.mp (one x) y ?_ z ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,a,u⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,b,v⟩

end PAK.Target

namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open scoped Classical

namespace Deletion

variable {n : ℕ} (r : External.Post n → ℕ)

/-- Reverse the order of the vertex indices within each copy.
The 38 blocks of 43 indices at each site may include unused ranks. -/
private def rank : Vertex n → ℕ
  | .inl i => 1634*n + r (.inl i)
  | .inr (.inl i) => 1634*n + r (.inr i)
  | .inr (.inr (i,k,v)) => 1634*i.val + 43*k.val + (42-v.val)

private theorem inj (hi : Function.Injective r) : Function.Injective (rank r) := by
  rintro (i|i|⟨i,k,v⟩) (j|j|⟨j,l,w⟩) eq <;>
    simp only [rank,Nat.add_left_cancel_iff] at eq
  · exact congrArg Sum.inl (Sum.inl.inj (hi eq))
  · cases hi eq
  · omega
  · cases hi eq
  · exact congrArg Sum.inr (congrArg Sum.inl (Sum.inr.inj (hi eq)))
  · omega
  · omega
  · omega
  · have e : i = j := Fin.ext (by omega)
    have f : k = l := Fin.ext (by omega)
    have g : v = w := Fin.ext (by omega)
    rw [e,f,g]

private def wrap : External.Post n → Vertex n
  | .inl i => A i
  | .inr i => B i

variable (D : Geography.Input) (c : Fin D.n → Bool) (f : External.Post D.n → ℕ)

private theorem post {x : External.Post D.n} {y : Vertex D.n}
    (a : (graph D c).Adj (wrap x) y) (lt : rank f (wrap x) < rank f y) :
    ∃ q, y = wrap q ∧ (External.graph D).Adj x q ∧ f x < f q := by
  rcases x with i|i
  · rcases a.2 with e|e
    · cases e with
      | entrance _ _ _ _ _ => simp only [rank,wrap,A,limb] at lt; omega
    · cases e with
      | route j _ h => exact ⟨.inr j,rfl,h,Nat.lt_of_add_lt_add_left lt⟩
  · rcases a.2 with e|e
    · cases e with
      | route _ j h => exact ⟨.inl j,rfl,h,Nat.lt_of_add_lt_add_left lt⟩
      | exit _ _ _ _ => simp only [rank,wrap,B,limb] at lt; omega
    · cases e

private theorem tree (i : Fin D.n) (k : Fin 38) (v : Fin 43) :
    ∃ p q, ∀ y, (graph D c).Adj (limb i k v) y → rank f (limb i k v) < rank f y →
      y = p ∨ y = q := by
  let t := copy (lab c i) k
  let w := t.parent[v.val - 1]?.getD 0
  let z := if k.val < 32 ∧ v.val = t.x then A i else B i
  have hh := label_cases c i
  refine ⟨limb i k ⟨w % 43,Nat.mod_lt _ (by decide)⟩,z,?_⟩
  intro y a lt
  rcases a.2 with e|e
  · cases e with
    | tree _ _ _ u link =>
      have uv := (edge_spec hh (valid_index hh k) link).1
      simp only [rank,limb] at lt
      omega
  · cases e with
    | tree _ _ u _ link =>
      have eq : w = u.val := by
        dsimp only [w,t]
        rw [link.2]
        rfl
      exact .inl (congrArg (limb i k) (Fin.ext (by simp only [eq,Nat.mod_eq_of_lt u.isLt])))
    | entrance _ _ _ hk mark => exact .inr (if_pos ⟨hk,mark⟩).symm
    | exit _ _ _ mark =>
      right
      apply Eq.symm
      apply if_neg
      rintro ⟨lt',eq⟩
      rcases mark with ⟨_,_,hy⟩|⟨hk,_⟩
      · have nd : t.marks.Nodup := (row_spec hh (valid_index hh k)).2.2.1
        exact (List.nodup_cons.mp nd).1 (List.mem_filterMap.mpr ⟨some v.val,hy,eq ▸ rfl⟩)
      · exact Nat.not_lt.mpr hk lt'

private theorem bound
    (one : ∀ x y z, (External.graph D).Adj x y → (External.graph D).Adj x z →
      f x < f y → f x < f z → y = z)
    (x : Vertex D.n) (s : Finset ↥(live D c))
    (hs : ∀ y ∈ s, (graph D c).Adj x y.val ∧ rank f x < rank f y.val) :
    s.card ≤ 2 := by
  have postBound (j : External.Post D.n) (e : x = wrap j) : s.card ≤ 2 := by
    subst x
    apply Nat.le_trans _ (by decide : 1 ≤ 2)
    apply Finset.card_le_one.mpr
    intro y hy z hz
    obtain ⟨u,ey,ay,ly⟩ := post D c f (hs y hy).1 (hs y hy).2
    obtain ⟨v,ez,az,lz⟩ := post D c f (hs z hz).1 (hs z hz).2
    exact Subtype.ext (ey.trans ((congrArg wrap (one _ u v ay az ly lz)).trans ez.symm))
  rcases x with i|i|⟨i,k,v⟩
  · exact postBound (.inl i) rfl
  · exact postBound (.inr i) rfl
  · obtain ⟨p,q,hpq⟩ := tree D c f i k v
    have sub : s.image Subtype.val ⊆ ({p,q} : Finset (Vertex D.n)) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_insert,Finset.mem_singleton]
      exact hpq _ (hs _ hz).1 (hs _ hz).2
    rw [← Finset.card_image_of_injective s Subtype.val_injective]
    exact (Finset.card_le_card sub).trans (Finset.card_le_two)

end Deletion

variable (D : Geography.Input) (c : Fin D.n → Bool)

open Deletion in
theorem board_degenerate (hr : External.Ranked (External.graph D)) :
    Target.Degenerate (boardGraph D c) 2 := by
  obtain ⟨f,hi,one⟩ := hr
  refine ⟨fun v => rank f v.val, (inj f hi).comp Subtype.val_injective, ?_⟩
  intro v
  exact bound D c f one v.val _ fun _ h => (Finset.mem_filter.mp h).2

theorem board_not_one : ¬ Target.Degenerate (boardGraph D c) 1 :=
  fun h => board_cycle D c (External.acyclic (Target.ranked h))

end PAK.Core
