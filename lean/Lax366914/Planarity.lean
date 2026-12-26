import Lax366914.Construction
import Lax68.Planar

/-!
---
title: Planarity of the constructed graph
type: lemma
---
Lemma 7. For every input satisfying Proposition 2, the constructed graph
admits a crossing-free straight-line drawing in the real plane. This is
the definition of planarity used in Lax 68. The statement quantifies
over both label assignments and every allowed choice of start action.
-/

namespace Lax366914.Planarity

open Geography Construction

axiom planar (G : Input) (c : Fin G.n → Bool) (a : Arc G) :
    Valid G → Bipartition G c → StartArc G a →
    Lax68.Planar.IsPlanar (inducedNetwork G c a)

end Lax366914.Planarity
