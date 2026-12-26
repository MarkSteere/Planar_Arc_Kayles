import PAK.Prepare
import PAK.GirthLower
import PAK.SizeGap
import PAK.Number

/-! Simultaneous exact graph bounds on the same numbered board that
preserves both the Grundy value and the starting winner. -/
namespace PAK.Reduction
open Lax366914.Geography
open Lax783278.Encoding (Graph)
open Lax68.Planar PAK.Construction PAK.Prepare PAK.Subdivision PAK.Core
open scoped Classical

/-- Any numbering of the actual live vertices is allowed. -/
def Output (D : Input) (H : Graph) : Prop :=
  ∃ G, ByPaper D G ∧ G.n ≤ max (3 * D.n / 2) (D.n + 2) ∧
    ∃ c, Bipartition G c ∧ ∃ (m : ℕ) (e : Fin m ≃ ↥(live G c)),
      H = Target.number (boardGraph G c) e ∧ 2 * m + 1109 ≤ 2003 * G.n

def Correct (D : Input) (H : Graph) : Prop :=
  Target.Exact H ∧
  Lax783278.Grundy.value H.graph Finset.univ = value D ∧
  (Winning D ↔ Lax783278.ArcKayles.Winning H.graph Finset.univ)

theorem numbered {D G : Input} (r : Ready D G) {c : Fin G.n → Bool}
    (hc : Bipartition G c) {m : ℕ} (e : Fin m ≃ ↥(live G c)) :
    Correct D (Target.number (boardGraph G c) e) := by
  have girth := le_antisymm (board_egirth_le G c) (board_girth_lower G c hc r.ranked)
  obtain ⟨ex,sg,win⟩ := Target.number_exact (boardGraph G c) e
    (board_connected G c hc r.connected r.deg.1) (board_planar G c r.deg r.bip r.plane)
    (board_bipartite G c hc) girth (board_degree_eq G c r.deg r.two)
    (board_degenerate G c r.ranked) (board_not_one G c)
  obtain ⟨val,w⟩ := board_correct G c hc (fun i => (r.deg.2 i).2.1)
  exact ⟨ex,sg.trans (val.trans r.sameValue),(win.trans (w.trans r.sameWinner)).symm⟩

/-- No assumption about a specific list, extension, coloring, rank,
drawing of the output, or enumeration of its vertices is required. -/
theorem paper (D : Input) (hd : Degrees D) (hb : ∃ c, Bipartition D c)
    (hp : IsPlanar (underlying D)) (conn : (underlying D).Connected) :
    ∃ H, Output D H ∧ Correct D H := by
  obtain ⟨G,op,r,sz⟩ := prepare D hd hb hp conn
  obtain ⟨c,hc,small⟩ := exists_smaller_board G r.bip
  let e := (Fintype.equivFin ↥(live G c)).symm
  exact ⟨_,⟨G,op,sz,c,hc,_,e,rfl,small⟩,numbered r hc e⟩

theorem degrees_of_valid {D : Input} (h : Valid D) : Degrees D :=
  ⟨h.2.2.2.1, fun i => ⟨(h.2.2.1 i).1,(h.2.2.1 i).2,h.1.2.2 i⟩⟩

/-- The exact mathematical output for every registered valid Geography input. -/
theorem exact_board (D : Input) (h : Valid D) :
    ∃ H : Graph, Output D H ∧
      2 * H.vertices + 1109 ≤ 2003 * max (3 * D.n / 2) (D.n + 2) ∧
      Target.Exact H ∧
      Lax783278.Grundy.value H.graph Finset.univ = value D ∧
      (Winning D ↔ Lax783278.ArcKayles.Winning H.graph Finset.univ) := by
  obtain ⟨H,op,ok⟩ := paper D (degrees_of_valid h) h.1.2.1 h.1.1 h.2.1
  refine ⟨H,op,?_,ok⟩
  obtain ⟨G,_,sz,c,_,m,e,rfl,sm⟩ := op
  exact sm.trans (Nat.mul_le_mul_left _ sz)

end PAK.Reduction
