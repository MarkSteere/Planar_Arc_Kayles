import PAK.Implication
import Lax366914Proofs.NKPolyOutput

/-! Use the graph output lemma of the Planar Node Kayles printer. The
matrix may use any common enumeration of the live vertices for rows
and columns, with no requirement to compute a preferred numbering. -/
namespace PAK.LocalPlan
open Lax366914.Geography PAK.Construction PAK.Core
open Lax783278.Encoding (Graph graphWord)
open Lax434930.PolynomialTime
open scoped Classical

variable {D G : Input} (plan : Plan D G) {c : Fin G.n → Bool} (hc : Bipartition G c)
include plan hc

theorem prints_of_iso (H : Graph)
    (iso : Nonempty (((graph G c).induce (↑(live G c) : Set (Vertex G.n))).Iso H.graph)) :
    Prints D (graphWord H) := by
  obtain ⟨f⟩ := iso
  let e : Fin H.vertices ≃ ↥(live G c) := f.symm.toEquiv
  refine ⟨G,plan,c,hc,H.vertices,e,?_⟩
  have eq : (boardGraph G c).comap e = H.graph :=
    SimpleGraph.ext (funext fun _ => funext fun _ => propext f.symm.map_adj_iff)
  unfold Target.number
  rw [eq]

/-- Arc Kayles specialization of the Node Kayles output theorem. -/
theorem prints_of_list (L : List (Vertex G.n)) (hn : L.Nodup)
    (hl : ∀ v, v ∈ L ↔ v ∈ live G c) :
    Prints D (List.replicate L.length true ++ [false] ++
      L.flatMap fun u => L.map fun v => decide ((graph G c).Adj u v)) := by
  obtain ⟨H,eq,iso⟩ := Lax366914Proofs.NKPoly.output_graph (graph G c) L hn (live G c) hl
  rw [← eq]
  exact prints_of_iso plan hc H iso

end PAK.LocalPlan
