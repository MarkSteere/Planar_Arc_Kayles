import PAK.Select
import PAK.SplitRank
import PAK.PreparedDegree
import PAK.SinkGame
import PAK.SinkDraw
import PAK.SinkConnected
import PAK.SinkRank
import PAK.SinkSelect

/-! Preparation of the source, with all size and game guarantees. -/
namespace PAK.Prepare
open Lax366914.Geography Lax68.Planar PAK.Subdivision
open scoped Classical

/-- Page 3. No restriction on the original cycles or choice of list is assumed. -/
theorem forest (D : Input) (hd : Degrees D) :
    ∃ es, External.Eligible D es ∧ 4 * es.length ≤ D.n ∧
      External.Ranked (External.graph (splitList D es)) ∧
      (External.graph (splitList D es)).IsAcyclic := by
  obtain ⟨es,he,sz,hr⟩ := External.select D hd
  have r := External.splitList_ranked D es hr
  exact ⟨es,he,sz,r,External.acyclic r⟩

/-- Conditions used for the simultaneous exact bounds. -/
structure Ready (D G : Input) : Prop where
  deg : Degrees G
  bip : ∃ c, Bipartition G c
  plane : IsPlanar (underlying G)
  connected : (underlying G).Connected
  ranked : External.Ranked (External.graph G)
  two : ∃ i, indegree G i = 2
  sameValue : value G = value D
  sameWinner : Winning G ↔ Winning D

/-- One of the two actual operations in the construction. -/
def ByPaper (D G : Input) : Prop :=
  (∃ es, External.Eligible D es ∧ 4 * es.length ≤ D.n ∧ G = splitList D es) ∨
  ((∀ i, indegree D i ≤ 1) ∧ ∃ v, outdegree D v = 0 ∧ G = Sink.extend D v)

variable (D : Input) (hd : Degrees D) (hb : ∃ c, Bipartition D c)
  (hp : IsPlanar (underlying D)) (conn : (underlying D).Connected)
include hd hb hp conn

theorem by_splits (es : List (Edge D.n)) (he : External.Eligible D es)
    (hr : External.Ranked (External.graph (splitList D es))) (ht : ∃ i, indegree D i = 2) :
    Ready D (splitList D es) ∧ (splitList D es).n = D.n + 2 * es.length := by
  obtain ⟨deg,bip,w,v,size⟩ := splitList_correct D es hd hb he.1 he.2
  exact ⟨⟨deg,bip,splitList_planar D es hp hb he.1 he.2,splitList_connected D es conn,hr,
    keep_two D es he.1 (fun e h => (he.2 e h).1) ht,v,w⟩,size⟩

theorem by_extension (v : Fin D.n) (hs : outdegree D v = 0) (hi : ∀ i, indegree D i ≤ 1) :
    Ready D (Sink.extend D v) := by
  obtain ⟨c,hc⟩ := hb
  exact ⟨Sink.degrees D v hd hs,⟨_,Sink.bipartition D v c hc⟩,Sink.planar D v hp conn,
    Sink.connected D v conn,Sink.ranked D v hi,⟨_,Sink.indegree_two D v⟩,
    Sink.value_eq D v hs,Sink.winning_iff D v hs⟩

/-- Page 10. If the source has no indegree-two vertex, it needs
a sink extension and no subdivisions. -/
theorem prepare :
    ∃ G, ByPaper D G ∧ Ready D G ∧ G.n ≤ max (3 * D.n / 2) (D.n + 2) := by
  by_cases h : ∃ i, indegree D i = 2
  · obtain ⟨es,he,sz,hr,_⟩ := forest D hd
    obtain ⟨r,e⟩ := by_splits D hd hb hp conn es he hr h
    exact ⟨_,.inl ⟨es,he,sz,rfl⟩,r,by omega⟩
  · have hi (i : Fin D.n) : indegree D i ≤ 1 := by
      have ne : indegree D i ≠ 2 := fun e => h ⟨i,e⟩
      have le := (hd.2 i).1
      omega
    obtain ⟨v,hs⟩ := Sink.exists_sink D hd.1 hi
    exact ⟨_,.inr ⟨hi,v,hs,rfl⟩,by_extension D hd hb hp conn v hs hi,le_max_right _ _⟩

end PAK.Prepare
