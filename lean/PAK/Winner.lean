import PAK.Low
import PAK.High
import PAK.Both
import PAK.EarlyMove

/-!
# Winner and game value on the constructed graph

All the position conditions of PAK.Board.Rules are discharged here.
The only input hypotheses are a bipartition and a bound on outdegree.
-/
namespace PAK.Core
open Lax366914 PAK.Construction
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

variable (D : Geography.Input) (c : Fin D.n → Bool) (hc : Geography.Bipartition D c)
local notation "L" => layout D c hc

theorem rules (hd : Goal.degree D) : (L).Rules (regular D c hc) where
  degree := hd
  unique := unique D c hc
  small := small D c hc
  balanced := balanced D c hc
  classify := classify D c hc
  follow := follow D c hc
  low := low D c hc
  supply := supply D c hc
  intoA := intoA D c hc
  exit := exit D c hc
  entry := entry D c hc
  early := early D c hc hd
  both := both D c hc hd
  internalHigh := internalHigh D c hc hd

theorem all_obligations : target := fun G b hb hd =>
  ⟨rules G b hb hd, initial G b hb⟩

theorem identity (hd : ∀ i, Geography.outdegree D i ≤ 2)
    {S : Finset (Vertex D.n)} (rs : regular D c hc S) :
    value (graph D c) S = (L).g S ^^^ (L).forest S ^^^ (L).H S :=
  Board.core_value (rules D c hc hd) rs

include hc in
theorem sameWinner (hd : ∀ i, Geography.outdegree D i ≤ 2) :
    value (graph D c) (live D c) = Geography.value D ∧
    (Winning (graph D c) (live D c) ↔ Geography.Winning D) :=
  Construction.sameWinner D c hc (rules D c hc hd) (initial D c hc)

/-- The board as a graph on its actual vertices. No dummy slots or missing
posts appear in its vertex type. -/
def boardGraph : SimpleGraph ↥(live D c) where
  Adj u v := (graph D c).Adj u.val v.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem board_value :
    value (boardGraph D c) Finset.univ = value (graph D c) (live D c) := by
  refine value_iso _ _ _ _ (fun v => v.val) (fun x _ => x.property)
    (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ _ _ => Iff.rfl)
  exact fun x hx => ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩

include hc in
/-- Ordinary unrestricted Arc Kayles starting with every vertex of the
actual output graph. The graph has no distinguished first move. -/
theorem board_correct (hd : ∀ i, Geography.outdegree D i ≤ 2) :
    value (boardGraph D c) Finset.univ = Geography.value D ∧
    (Winning (boardGraph D c) Finset.univ ↔ Geography.Winning D) := by
  obtain ⟨v,w⟩ := sameWinner D c hc hd
  refine ⟨(board_value D c).trans v, ?_⟩
  rw [PAK.winning_iff, board_value, ← PAK.winning_iff, w]

open Subdivision in
/-- Any list of distinct eligible arcs can be used. Finding a particular
list giving the desired geometry is a separate graph problem. -/
theorem prepared (es : List (Geography.Edge D.n))
    (hd : Degrees D) (hb : ∃ b, Geography.Bipartition D b) (hn : es.Nodup)
    (he : ∀ e ∈ es, D.arc e.1 e.2 ∧ Geography.indegree D e.2 = 2) :
    let G := splitList D es
    (∃ b, Geography.Bipartition G b) ∧
    ∀ b, Geography.Bipartition G b →
      value (boardGraph G b) Finset.univ = Geography.value D ∧
      (Winning (boardGraph G b) Finset.univ ↔ Geography.Winning D) := by
  obtain ⟨deg,bip,w,v,_⟩ := splitList_correct D es hd hb hn he
  refine ⟨bip, ?_⟩
  intro b h
  obtain ⟨sg,win⟩ := board_correct (splitList D es) b h (fun i => (deg.2 i).2.1)
  exact ⟨sg.trans v,win.trans w⟩

end PAK.Core
