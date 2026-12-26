import PAK.KeyBoardMap

/-! On live descriptors the arc test captures precisely the four
constructors of Wire. This also identifies the two induced graphs. -/
namespace PAK.Keys.Layout
open Lax366914.Geography PAK.Data
open PAK.Construction (Vertex A B limb lab Wire)
open scoped Classical
variable {D G : Input} (l : Layout D G)
variable {c : Fin D.n → Bool} {b : Fin G.n → Bool}

private def raw (G : Input) (b : Fin G.n → Bool) : Vertex G.n → Vertex G.n → Prop
  | .inr (.inl i), .inl j => G.arc i j
  | .inl i, .inr (.inr (j,k,v)) =>
      i = j ∧ k.val < 32 ∧ v.val = (copy (lab b i) k).x
  | .inr (.inl i), .inr (.inr (j,k,v)) =>
      i = j ∧ ((24 ≤ k.val ∧ k.val < 32 ∧ some v.val ∈ (copy (lab b i) k).ys) ∨
      (32 ≤ k.val ∧ v.val = (copy (lab b i) k).x))
  | .inr (.inr (i,k,u)), .inr (.inr (j,m,v)) =>
      i = j ∧ k = m ∧ (copy (lab b i) k).link u.val v.val
  | _,_ => False

private theorem raw_iff {x y : Vertex G.n} : raw G b x y ↔ Wire G b x y := by
  constructor
  · rcases x with i|i|⟨i,k,u⟩ <;> rcases y with j|j|⟨j,m,v⟩ <;>
      intro h <;> try exact False.elim h
    · obtain ⟨rfl,hk,mark⟩ := h
      exact .entrance i m v hk mark
    · exact .route i j h
    · obtain ⟨rfl,mark⟩ := h
      exact .exit i m v mark
    · obtain ⟨rfl,rfl,link⟩ := h
      exact .tree i k u v link
  · intro h
    cases h with
    | route _ _ a => exact a
    | entrance _ _ _ hk mark => exact ⟨rfl,hk,mark⟩
    | exit _ _ _ mark => exact ⟨rfl,mark⟩
    | tree _ _ _ _ link => exact ⟨rfl,rfl,link⟩

variable (ht : ∀ i, present D i → b (l.atKey i) = tone D c i)
include ht

theorem board_arc {x y : Cell D.n} (hx : present D (site x)) (hy : present D (site y)) :
    arc D c x y ↔ Wire G b (l.board x) (l.board y) := by
  rw [← raw_iff]
  have eq := l.key_eq hx hy
  have links := l.edges _ _ hx hy
  have lbl := l.board_label ht hx
  rcases x with i|i|⟨i,k,u⟩ <;> rcases y with j|j|⟨j,m,v⟩ <;>
    simp only [site] at eq links lbl <;> simp [arc,raw,board,A,B,limb,eq,links,lbl]

theorem board_adj {x y : Cell D.n} (hx : live D c x) (hy : live D c y) :
    (graph D c).Adj x y ↔ (Construction.graph G b).Adj (l.board x) (l.board y) := by
  have a := live_present hx
  have d := live_present hy
  rw [graph,Construction.graph, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj,
    l.board_arc ht a d, l.board_arc ht d a,ne_eq,ne_eq,l.board_eq a d]

theorem board_iso :
    Nonempty (((graph D c).induce {x | live D c x}).Iso
      ((Construction.graph G b).induce (↑(Construction.live G b) : Set (Vertex G.n)))) := by
  refine ⟨⟨(l.board_bij ht).equiv l.board,?_⟩⟩
  intro x y
  exact (l.board_adj ht x.property y.property).symm

end PAK.Keys.Layout
