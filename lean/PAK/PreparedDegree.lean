import PAK.Structure

/-! A previously attained indegree survives every eligible subdivision.
In particular, a nonempty subdivision list itself suffices for degree 34. -/

namespace PAK.Subdivision
open Lax366914.Geography

theorem keep_two (D : Input) (es : List (Edge D.n))
    (hn : es.Nodup) (he : ∀ e ∈ es, D.arc e.1 e.2)
    (ht : ∃ i, indegree D i = 2) : ∃ i, indegree (splitList D es) i = 2 := by
  induction D, es using splitList.induct with
  | case1 D => rwa [splitList]
  | case2 D e rest ih =>
    rw [List.map_subtype (g := Prod.map (@old D.n) (@old D.n)) (fun _ _ => rfl),
        List.unattach_attach] at ih
    obtain ⟨i,hi⟩ := ht
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp hn
    have ho : Function.Injective (@old D.n) := fun _ _ h => by simpa [old] using h
    rw [splitList]
    refine ih (nd.map (ho.prodMap ho)) ?_
      ⟨old i, (indegree_old D e.1 e.2 (he e (List.mem_cons_self ..)) i).trans hi⟩
    intro f hf
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    refine .inl ⟨j.1,j.2,he j (List.mem_cons_of_mem _ hj),?_,rfl,rfl⟩
    exact fun eq => ne ((Prod.ext eq.1 eq.2 : j = e) ▸ hj)
end PAK.Subdivision

namespace PAK.Core
open Lax366914 Subdivision
open scoped Classical

theorem prepared_degree_eq (D : Geography.Input) (es : List (Geography.Edge D.n))
    (hd : Degrees D) (hb : ∃ c, Geography.Bipartition D c)
    (hn : es.Nodup) (he : ∀ e ∈ es, D.arc e.1 e.2 ∧ Geography.indegree D e.2 = 2)
    (h : es ≠ [] ∨ ∃ i, Geography.indegree D i = 2) :
    ∀ b, (boardGraph (splitList D es) b).maxDegree = 34 := by
  have ht : ∃ i, Geography.indegree D i = 2 := by
    rcases h with ne|ht
    · obtain ⟨e,hm⟩ := List.exists_mem_of_ne_nil es ne
      exact ⟨e.2,(he e hm).2⟩
    · exact ht
  exact fun b => board_degree_eq _ b (splitList_correct D es hd hb hn he).1
    (keep_two D es hn (fun e hm => (he e hm).1) ht)

end PAK.Core
