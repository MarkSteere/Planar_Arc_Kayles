import PAK.KeyBoardDefs

/-! A layout maps present keys bijectively to prepared source vertices.
Its componentwise extension is a bijection on live board vertices. -/
namespace PAK.Keys
open Lax366914.Geography
open PAK.Construction (Vertex A B limb lab)
open scoped Classical

def site {n : ℕ} : Cell n → Key n
  | .inl i | .inr (.inl i) | .inr (.inr (i,_,_)) => i

theorem live_present {D : Input} {c : Fin D.n → Bool} {x : Cell D.n}
    (hx : live D c x) : present D (site x) := by
  rcases x with i|i|⟨i,k,v⟩
  · exact hx.1
  · exact hx
  · exact hx.1

namespace Layout
variable {D G : Input} (l : Layout D G)

def board : Cell D.n → Vertex G.n
  | .inl i => A (l.atKey i)
  | .inr (.inl i) => B (l.atKey i)
  | .inr (.inr (i,k,v)) => limb (l.atKey i) k v

theorem key_eq {x y : Key D.n} (hx : present D x) (hy : present D y) :
    l.atKey x = l.atKey y ↔ x = y :=
  ⟨l.inj _ _ hx hy,congrArg l.atKey⟩

theorem board_eq {x y : Cell D.n} (hx : present D (site x)) (hy : present D (site y)) :
    l.board x = l.board y ↔ x = y := by
  have eq := l.key_eq hx hy
  rcases x with i|i|⟨i,k,v⟩ <;> rcases y with j|j|⟨j,m,w⟩ <;>
    simp [site,board,A,B,limb] at eq ⊢ <;> simp [eq]

theorem board_onto (x : Vertex G.n) : ∃ y, present D (site y) ∧ l.board y = x := by
  rcases x with i|i|⟨i,k,v⟩ <;> obtain ⟨j,hj,rfl⟩ := l.onto i
  · exact ⟨.inl j,hj,rfl⟩
  · exact ⟨.inr (.inl j),hj,rfl⟩
  · exact ⟨.inr (.inr (j,k,v)),hj,rfl⟩

variable {c : Fin D.n → Bool} {b : Fin G.n → Bool}
variable (ht : ∀ i, present D i → b (l.atKey i) = tone D c i)
include ht

theorem board_label {i : Key D.n} (hi : present D i) :
    lab b (l.atKey i) = label (tone D c i) := by rw [lab,ht i hi,label]

theorem board_live {x : Cell D.n} (hx : present D (site x)) :
    live D c x ↔ l.board x ∈ Construction.live G b := by
  have hs : present D (start D) := .inl rfl
  have eq := l.key_eq hx hs
  rw [l.init] at eq
  have lbl := l.board_label ht hx
  rcases x with i|i|⟨i,k,v⟩ <;>
    simp only [site] at hx eq lbl <;>
    simp [live,board,A,B,limb,Construction.live,Construction.present,hx,eq,lbl]

theorem board_bij :
    Set.BijOn l.board {x | live D c x} (↑(Construction.live G b) : Set (Vertex G.n)) := by
  refine ⟨fun _ hx => (l.board_live ht (live_present hx)).mp hx,?_,?_⟩
  · exact fun _ hx _ hy => (l.board_eq (live_present hx) (live_present hy)).mp
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := l.board_onto v
    exact ⟨x,(l.board_live ht hx).mpr hv,rfl⟩

end Layout
end PAK.Keys
