import PAK.Planarity
import PAK.BoardDegree
import PAK.BoardSize

/-! The same small board has all the properties proved so far. -/
namespace PAK.Core
open Lax366914 Lax68.Planar PAK.Construction Subdivision
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

/-- Combine the graph guarantees, actual size, value and winner for a single choice
of coloring. The list need only consist of distinct arcs into indegree-two heads. -/
theorem prepared_board (D : Geography.Input) (es : List (Geography.Edge D.n))
    (hd : Degrees D) (hb : ∃ c, Geography.Bipartition D c)
    (hp : IsPlanar (Geography.underlying D)) (conn : (Geography.underlying D).Connected)
    (hn : es.Nodup) (he : ∀ e ∈ es, D.arc e.1 e.2 ∧ Geography.indegree D e.2 = 2) :
    let G := splitList D es
    ∃ b, Geography.Bipartition G b ∧
      IsPlanar (boardGraph G b) ∧ (boardGraph G b).Connected ∧
      (boardGraph G b).IsBipartite ∧ (boardGraph G b).maxDegree ≤ 34 ∧
      Fintype.card ↥(live G b) ≤ 2003 * (D.n + 2 * es.length) / 2 - 550 ∧
      Fintype.card ↥(live G b) ≤ 22033 * D.n / 6 - 550 ∧
      value (boardGraph G b) Finset.univ = Geography.value D ∧
      (Winning (boardGraph G b) Finset.univ ↔ Geography.Winning D) := by
  obtain ⟨b,hb',s,t⟩ := exists_small_prepared_board D es hd hb hn he
  obtain ⟨deg, _⟩ := splitList_correct D es hd hb hn he
  exact ⟨b,hb',prepared_planar D es hd hb hp hn he b,
    board_connected _ b hb' (splitList_connected D es conn) deg.1,
    board_bipartite _ b hb',board_degree _ b deg,s,t,(prepared D es hd hb hn he).2 b hb'⟩

end PAK.Core
