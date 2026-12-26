import Lax783278.Encoding
import PAK.BoardDegeneracy
import Lax68.Planar

/-! Verbatim interfaces for the mathematical reduction. See ORIGINS.md.
These excerpts omit the binary encoders and machine definitions. -/
namespace PAK.Target
open scoped Classical
open Lax783278.Encoding (Graph)

/-- Extended girth is infinite on forests, so these meet the lower bound. -/
def Bounded (H : Graph) : Prop :=
  H.graph.Connected ∧
  Lax68.Planar.IsPlanar H.graph ∧
  H.graph.IsBipartite ∧
  10 ≤ H.graph.egirth ∧
  H.graph.maxDegree ≤ 34 ∧
  Degenerate H.graph 2

/-- All three bounds attained simultaneously. -/
def Exact (H : Graph) : Prop :=
  Bounded H ∧ H.graph.egirth = 10 ∧ H.graph.maxDegree = 34 ∧
  ¬ Degenerate H.graph 1

end PAK.Target
