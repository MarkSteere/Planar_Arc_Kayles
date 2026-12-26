import PAK.PassageDefs
import PAK.Rank
import PAK.Rows
import Mathlib.Combinatorics.SimpleGraph.Girth

/-! Two extremal arguments for cycles contained entirely in the trees
or entirely in the external post graph. -/
namespace PAK.ShortCycle
open Lax366914 PAK.Construction PAK.Passage PAK.Core PAK.Data SimpleGraph
open scoped Classical

private theorem cycle_pair {V : Type} {H : SimpleGraph V} {a : V} {p : H.Walk a a}
    (hp : p.IsCycle) {x : V} (hx : x ∈ p.support) :
    ∃ y ∈ p.support, ∃ z ∈ p.support, y ≠ z ∧ H.Adj x y ∧ H.Adj x z := by
  let q := p.rotate x hx
  have hq : q.IsCycle := hp.rotate hx
  refine ⟨q.snd, ?_, q.penultimate, ?_, hq.snd_ne_penultimate,
    Walk.adj_snd hq.not_nil, (Walk.adj_penultimate hq.not_nil).symm⟩
  · exact (p.mem_support_rotate_iff x hx).mp (q.getVert_mem_support 1)
  · exact (p.mem_support_rotate_iff x hx).mp (q.getVert_mem_support (q.length-1))

variable {D : Geography.Input} {c : Fin D.n → Bool}
local notation "S" => {u : Vertex D.n // u ∈ live D c}
local notation "G" => boardGraph D c

private def position {n : ℕ} : Vertex n → ℕ
  | .inr (.inr (_,_,v)) => v.val
  | _ => 0

private theorem limb_repr {n : ℕ} {x : Vertex n} (h : ¬ IsPost x) :
    ∃ i k v, x = limb i k v := by
  rcases x with i|i|⟨i,k,v⟩
  · exact (h (.inl ⟨i,rfl⟩)).elim
  · exact (h (.inr ⟨i,rfl⟩)).elim
  · exact ⟨i,k,v,rfl⟩

private theorem smaller {i : Fin D.n} {k : Fin 38} {v : Fin 43} {y : Vertex D.n}
    (hy : ¬ IsPost y) (h : (Construction.graph D c).Adj (limb i k v) y)
    (le : position y ≤ position (limb i k v)) :
    ∃ u : Fin 43, y = limb i k u ∧ (copy (lab c i) k).link u.val v.val := by
  obtain ⟨j,l,w,rfl⟩ := limb_repr hy
  rcases h.2 with f|f
  · cases f with
    | tree _ _ _ _ link =>
      have lt := (edge_spec (label_cases c i) (valid_index (label_cases c i) k) link).1
      exact (Nat.not_le_of_gt lt le).elim
  · cases f with
    | tree _ _ _ _ link => exact ⟨_,rfl,link⟩

/-- Among the tree vertices of a cycle avoiding the posts, one would have
maximal index in its tree and would need two parents. -/
theorem hits_post {a : S} {p : (G).Walk a a} (hp : p.IsCycle) :
    ∃ x ∈ p.support, IsPost x.val := by
  by_contra! no
  obtain ⟨x,mx,m⟩ := Finset.exists_max_image p.support.toFinset
    (fun x => position x.val) ⟨a,List.mem_toFinset.mpr p.start_mem_support⟩
  have hx := List.mem_toFinset.mp mx
  obtain ⟨y,hy,z,hz,ne,hxy,hxz⟩ := cycle_pair hp hx
  obtain ⟨i,k,v,h⟩ := limb_repr (no x hx)
  have step (w : S) (hw : w ∈ p.support) (e : (G).Adj x w) :
      ∃ u : Fin 43, w.val = limb i k u ∧ (copy (lab c i) k).link u.val v.val := by
    apply smaller (no w hw)
    · rw [← h]
      exact e
    · rw [← h]
      exact m w (List.mem_toFinset.mpr hw)
  obtain ⟨uy,ey,ly⟩ := step y hy hxy
  obtain ⟨uz,ez,lz⟩ := step z hz hxz
  have same : uy = uz := Fin.ext (Option.some.inj (ly.2.symm.trans lz.2))
  exact ne (Subtype.ext (ey.trans ((congrArg (limb i k) same).trans ez.symm)))


private def project {n : ℕ} : Vertex n → External.Post n
  | .inl i => .inl i
  | .inr (.inl i) => .inr i
  | .inr (.inr (i,_,_)) => .inl i

private theorem proj_inj {n : ℕ} {x y : Vertex n} (hx : IsPost x) (hy : IsPost y)
    (h : project x = project y) : x = y := by
  rcases hx with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases hy with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
    simp [project, A, B] at h ⊢ <;> exact h

private theorem proj_adj {x y : Vertex D.n} (hx : IsPost x) (hy : IsPost y)
    (h : (Construction.graph D c).Adj x y) :
    (External.graph D).Adj (project x) (project y) := by
  rcases hx with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases hy with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
    rcases h.2 with e|e <;> cases e <;> assumption

theorem same_phase (hc : Geography.Bipartition D c) {x y : S}
    (hx : IsPost x.val) (hy : IsPost y.val) (h : (G).Adj x y) :
    phase c x.val = phase c y.val := by
  have ha := proj_adj hx hy (show (Construction.graph D c).Adj x.val y.val from h)
  rcases hx with ⟨i,hi⟩|⟨i,hi⟩ <;> rcases hy with ⟨j,hj⟩|⟨j,hj⟩ <;> rw [hi,hj] at ha ⊢
  · exact False.elim ha
  · have ne := hc j i ha
    change c i = !(c j)
    cases ei : c i <;> cases ej : c j <;> simp_all
  · have ne := hc i j ha
    change (!(c i)) = c j
    cases ei : c i <;> cases ej : c j <;> simp_all
  · exact False.elim ha

/-- When all vertices of a cycle are posts, its least-ranked vertex has
two neighbors of larger rank in the external graph. -/
theorem needs_limb (hr : External.Ranked (External.graph D))
    {a : S} {p : (G).Walk a a} (hp : p.IsCycle)
    (allp : ∀ x ∈ p.support, IsPost x.val) : False := by
  obtain ⟨r,inj,one⟩ := hr
  obtain ⟨x,mx,m⟩ := Finset.exists_min_image p.support.toFinset
    (fun x => r (project x.val)) ⟨a,List.mem_toFinset.mpr p.start_mem_support⟩
  have hx := List.mem_toFinset.mp mx
  obtain ⟨y,hy,z,hz,ne,hxy,hxz⟩ := cycle_pair hp hx
  have step (w : S) (hw : w ∈ p.support) (e : (G).Adj x w) :
      (External.graph D).Adj (project x.val) (project w.val) ∧
      r (project x.val) < r (project w.val) := by
    have edge := proj_adj (allp x hx) (allp w hw)
      (show (Construction.graph D c).Adj x.val w.val from e)
    exact ⟨edge,lt_of_le_of_ne (m w (List.mem_toFinset.mpr hw)) (fun eq => edge.ne (inj eq))⟩
  obtain ⟨l,lt⟩ := step y hy hxy
  obtain ⟨u,ut⟩ := step z hz hxz
  exact ne (Subtype.ext (proj_inj (allp y hy) (allp z hz) (one _ _ _ l u lt ut)))

end PAK.ShortCycle
