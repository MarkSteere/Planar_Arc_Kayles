import Lax366914.Reduction
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

namespace Lax366914Proofs.NKPoly

open scoped Classical

/-- Label a graph by the order in which the active vertices were emitted.
The same list supplies rows and columns of the adjacency matrix. -/
theorem output_graph {V : Type} [Fintype V] (H : SimpleGraph V) (L : List V) (hn : L.Nodup)
    (S : Finset V) (h : ∀ v, v ∈ L ↔ v ∈ S) :
    ∃ A : Lax783278.Encoding.Graph, Lax783278.Encoding.graphWord A =
      (List.replicate L.length true ++ [false] ++
        L.flatMap (fun u => L.map (fun v => decide (H.Adj u v)))) ∧
      Nonempty ((H.induce (↑S : Set V)).Iso A.graph) := by
  let read : Fin L.length → (↑S : Set V) := fun i =>
    ⟨L.get i, (h _).mp (List.get_mem _ i)⟩
  have hread : Function.Bijective read := by
    constructor
    · intro i j hij
      exact List.nodup_iff_injective_get.mp hn (congrArg Subtype.val hij)
    · intro v
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((h v.val).mpr v.property)
      exact ⟨i, Subtype.ext hi⟩
  let e := Equiv.ofBijective read hread
  refine ⟨⟨L.length, H.comap L.get⟩, ?_, ⟨(SimpleGraph.Iso.comap e (H.induce (↑S : Set V))).symm⟩⟩
  have order : (List.finRange L.length).map L.get = L := List.map_get_finRange L
  have matrix (l : List V) (hl : (List.finRange L.length).map L.get = l) :
      (List.finRange L.length).flatMap
        (fun u => (List.finRange L.length).map (fun v => decide (H.Adj (L.get u) (L.get v)))) =
      l.flatMap (fun u => l.map (fun v => decide (H.Adj u v))) := by
    subst l
    simp only [List.flatMap_map, List.map_map, Function.comp_def]
  exact congrArg (fun w => List.replicate L.length true ++ [false] ++ w) (matrix L order)

end Lax366914Proofs.NKPoly
