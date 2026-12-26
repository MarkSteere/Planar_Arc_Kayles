import PAK.Rank

namespace PAK.External
open SimpleGraph
open scoped Classical
variable {V : Type} {G : SimpleGraph V}

/-- A cycle would give two later neighbors at its earliest vertex. -/
theorem acyclic (hr : Ranked G) : G.IsAcyclic := by
  obtain ⟨r,inj,one⟩ := hr
  intro v p hp
  obtain ⟨x,hx,small⟩ := p.support.toFinset.exists_min_image r
    ⟨v,List.mem_toFinset.mpr p.start_mem_support⟩
  have h := List.mem_toFinset.mp hx
  let q := p.rotate x h
  have hc : q.IsCycle := hp.rotate h
  have gt (z : V) (hz : z ∈ q.support) (a : G.Adj x z) : r x < r z :=
    lt_of_le_of_ne (small z (List.mem_toFinset.mpr ((p.mem_support_rotate_iff x h).mp hz)))
      (fun eq => a.ne (inj eq))
  have l := q.adj_snd hc.not_nil
  have u := (q.adj_penultimate hc.not_nil).symm
  exact hc.snd_ne_penultimate
    (one x _ _ l u (gt _ (q.getVert_mem_support 1) l)
      (gt _ (q.getVert_mem_support (q.length-1)) u))

end PAK.External
