# Third-party material

The file DrawingProbe.lean contains excerpts from [Direct proofs for planar graph classes](https://github.com/lax-archive/lax-submissions/tree/933c977cb4da25cafb15ec6c36e7217f27f80a05/planar-class-proofs/proofs/Lax303502Proofs) by Clemens Kuske, commit 933c977cb4da25cafb15ec6c36e7217f27f80a05, under Apache License 2.0. See LICENSE. The imported portions have been combined under a local namespace and their imports adjusted. The collection omits unused declarations and namespace openings, adds closing namespace statements, and preserves the selected proof bodies. The original credits to Diestel and Kaiser are retained. No topological obstruction or Kuratowski characterization is included.

The six excerpts come from the following files.

- PlaneCells.lean
- EdgeContraction.lean
- SmallPlanar.lean
- DrawingStability.lean
- VertexSplit.lean
- CyclicVertexSplit.lean

The draft removes the entire EdgeGeometry.lean excerpt and the unused
declarations contractMap_self, contractMap_surjective,
isOpen_separatedPlacement, drawing_eventually_separated and
planar_of_vertex_split. The remaining geometric proof bodies are unchanged.

The readout in DFS.lean adapts the two-pop construction in Membership.lean
from *Arc Kayles is PSPACE-complete* by Édouard Bonnet and gpt-6-astra
(Lax 783278, Apache 2.0).
The code generalizes that construction to a game-independent evaluator.
[Original module](https://github.com/EdouardBonnet/arc-kayles/blob/69f52e4edbc03ab31c63f2252c11b8edafb0b338/proofs/Lax783278Proofs/Membership.lean)
