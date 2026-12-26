import PAK.PassageMarks

/-! Lower bounds for a walk that enters a tree and reaches a post.
The first subsequent post suffices, even if the same post recurs later. -/
namespace PAK.Passage
open Lax366914 PAK.Construction PAK.Core PAK.Data SimpleGraph

private theorem as_limb {n : ℕ} {x : Vertex n} (h : ¬ IsPost x) :
    ∃ i k v, x = limb i k v := by
  rcases x with i|i|⟨i,k,v⟩
  · exact (h (.inl ⟨i,rfl⟩)).elim
  · exact (h (.inr ⟨i,rfl⟩)).elim
  · exact ⟨i,k,v,rfl⟩

variable {D : Geography.Input} {c : Fin D.n → Bool}
  {x u y : ↥(live D c)} {i : Fin D.n} {k : Fin 38} {v : Fin 43}
local notation "G" => boardGraph D c

private theorem limb_step {z : Vertex D.n} (hz : ¬ IsPost z)
    (e : (graph D c).Adj (limb i k v) z) :
    ∃ w, z = limb i k w ∧
      ((copy (lab c i) k).link v.val w.val ∨ (copy (lab c i) k).link w.val v.val) := by
  obtain ⟨j,l,w,rfl⟩ := as_limb hz
  rcases e.2 with a|a
  · cases a with
    | tree _ _ _ _ link => exact ⟨w,rfl,.inl link⟩
  · cases a with
    | tree _ _ _ _ link => exact ⟨w,rfl,.inr link⟩

private theorem first_post (q : (G).Walk u y)
    (hy : IsPost y.val) (hint : ∀ z ∈ q.support, IsPost z.val → z = y)
    (hu : u.val = limb i k v) :
    ∃ (z : ↥(live D c)) (w : Fin 43) (n : ℕ),
      z.val = limb i k w ∧ s(z,y) ∈ q.edges ∧ n+1 ≤ q.length ∧
      Distances.Walk (copy (lab c i) k) v.val w.val n := by
  induction q generalizing v with
  | nil =>
    rw [hu] at hy
    simp [IsPost,limb,A,B] at hy
  | @cons a b d edge p ih =>
    by_cases hp : IsPost b.val
    · have eq := hint b (p.support_subset_support_cons edge p.start_mem_support) hp
      refine ⟨a,v,0,hu,?_,by simp,.nil _⟩
      rw [Walk.edges_cons, List.mem_cons]
      exact .inl (congrArg (fun t => s(a,t)) eq.symm)
    · have e : (graph D c).Adj a.val b.val := edge
      rw [hu] at e
      obtain ⟨w,bw,link⟩ := limb_step hp e
      obtain ⟨z,l,n,hz,mem,bound,walk⟩ :=
        ih hy (fun t ht => hint t (p.support_subset_support_cons edge ht)) bw
      refine ⟨z,l,n+1,hz,?_,?_,.step link walk⟩
      · exact List.mem_cons_of_mem _ mem
      · rw [Walk.length_cons]
        exact Nat.succ_le_succ bound

/-- A trail between posts via a tree must use distinct spokes. Returning via
a second exit mark costs at least ten edges. Crossing between posts of the
same site changes phase and costs at least six edges. -/
theorem passage (e : (G).Adj x u) (q : (G).Walk u y)
    (hx : IsPost x.val) (hy : IsPost y.val) (hu : ¬ IsPost u.val)
    (hint : ∀ z ∈ q.support, IsPost z.val → z = y) (ht : (Walk.cons e q).IsTrail) :
    10 ≤ (Walk.cons e q).length ∨
      (phase c x.val ≠ phase c y.val ∧ 6 ≤ (Walk.cons e q).length) := by
  obtain ⟨i,k,v,hv⟩ := as_limb hu
  obtain ⟨z,w,n,hz,mem,bound,walk⟩ := first_post q hy hint hv
  have a : (graph D c).Adj x.val u.val := e
  have b : (graph D c).Adj y.val z.val := (q.adj_of_mem_edges mem).symm
  rw [hv] at a
  rw [hz] at b
  have ne : x.val = y.val → v ≠ w := by
    rintro eq rfl
    have hxy : x = y := Subtype.ext eq
    have huz : u = z := Subtype.ext (hv.trans hz.symm)
    apply ((Walk.isTrail_cons e q).mp ht).2
    have hpair : s(x,u) = s(z,y) := by rw [hxy,huz,Sym2.eq_swap]
    rw [hpair]
    exact mem
  rw [Walk.length_cons]
  rcases spoke_bounds hx hy a b ne walk with lo|⟨fl,lo⟩
  · exact .inl (by omega)
  · exact .inr ⟨fl,by omega⟩

end PAK.Passage
