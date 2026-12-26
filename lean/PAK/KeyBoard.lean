import PAK.KeyLayout
import PAK.KeyBoardIso
import PAK.Emit

/-! Connect the graph printed on descriptors to the mathematical board.
The common enumeration used for the matrix can have any order. -/
namespace PAK.Keys
open Lax366914.Geography Lax783278.Encoding
open scoped Classical

theorem prints_of_iso {D : Input} (h : Valid D) (c : Fin D.n → Bool)
    (hc : Bipartition D c) (H : Graph)
    (iso : Nonempty (((graph D c).induce {x | live D c x}).Iso H.graph)) :
    LocalPlan.Prints D (graphWord H) := by
  obtain ⟨G,plan,⟨l⟩⟩ := exists_layout D h
  obtain ⟨b,hb,ht⟩ := exists_tone l c hc
  obtain ⟨f⟩ := l.board_iso ht
  obtain ⟨g⟩ := iso
  exact LocalPlan.prints_of_iso plan hb H ⟨RelIso.trans f.symm g⟩

theorem prints_of_filter {D : Input} (h : Valid D) (c : Fin D.n → Bool)
    (hc : Bipartition D c) (H : Graph)
    (iso : Nonempty (((graph D c).induce
      (↑(Finset.univ.filter (live D c)) : Set (Cell D.n))).Iso H.graph)) :
    LocalPlan.Prints D (graphWord H) := by
  have eq : (↑(Finset.univ.filter (live D c)) : Set (Cell D.n)) = {x | live D c x} := by
    ext
    simp
  rw [eq] at iso
  exact prints_of_iso h c hc H iso

end PAK.Keys
