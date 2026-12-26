import PAK.Winner
import Lax68.Planar

/-!
# The intermediate graph of posts and base edges

Each site has two post locations, including the unused entrance at the
start. Keep all base edges until all the sites have been inserted. We
then restrict to the vertices and edges of the actual Arc Kayles board.
-/

namespace PAK.Geometry
open Lax366914 PAK.Construction PAK.Data
open Lax68.Planar Lax68.StraightLineDrawings
open scoped Classical

abbrev Post (n : ℕ) := Fin n ⊕ Fin n

/-- The left post is A, the right post is B. Besides the edges for the
arcs this graph includes the temporary segment AᵢBᵢ at each site. -/
def postGraph (D : Geography.Input) : SimpleGraph (Post D.n) :=
  SimpleGraph.fromRel fun u v =>
    ∃ i j, u = .inr i ∧ v = .inl j ∧ (i = j ∨ D.arc i j)

/-- Transfer a drawing to any graph included in it. Edges may be deleted. -/
def drawVia {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (p : StraightLineDrawing H) (f : V → W) (inj : Function.Injective f)
    (map : ∀ ⦃u v⦄, G.Adj u v → H.Adj (f u) (f v)) : StraightLineDrawing G := by
  refine ⟨p.point ∘ f, p.injective.comp inj, ?_, ?_⟩
  · intro a b c e n m
    exact p.noVertexOnEdge (map e) (fun eq => n (inj eq)) (fun eq => m (inj eq))
  · intro a b c d e g dis
    apply p.disjointEdges (map e) (map g)
    simp only [Set.disjoint_left, Set.mem_insert_iff, Set.mem_singleton_iff] at dis ⊢
    rintro x (rfl | rfl) (l | l)
    · exact dis (Or.inl rfl) (Or.inl (inj l))
    · exact dis (Or.inl rfl) (Or.inr (inj l))
    · exact dis (Or.inr rfl) (Or.inl (inj l))
    · exact dis (Or.inr rfl) (Or.inr (inj l))

theorem planar_of_inclusion {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsPlanar H) (f : V → W) (inj : Function.Injective f)
    (map : ∀ ⦃u v⦄, G.Adj u v → H.Adj (f u) (f v)) : IsPlanar G := by
  obtain ⟨p⟩ := h
  exact ⟨drawVia p f inj map⟩

namespace Assembly

variable {D : Geography.Input} {c : Fin D.n → Bool} {s : Finset (Fin D.n)}

def included {n : ℕ} (c : Fin n → Bool) (s : Finset (Fin n)) : Vertex n → Prop
  | .inl _ | .inr (.inl _) => True
  | .inr (.inr (i,k,v)) => i ∈ s ∧ v.val < (copy (lab c i) k).n

abbrev Frame {n : ℕ} (c : Fin n → Bool) (s : Finset (Fin n)) :=
  {x : Vertex n // included c s x}

def fa {n : ℕ} (c : Fin n → Bool) (s : Finset (Fin n)) (i : Fin n) : Frame c s :=
  ⟨A i, trivial⟩

def fb {n : ℕ} (c : Fin n → Bool) (s : Finset (Fin n)) (i : Fin n) : Frame c s :=
  ⟨B i, trivial⟩

/-- The intermediate graph after adding the ordinary sites indexed by s. -/
def frame (D : Geography.Input) (c : Fin D.n → Bool) (s : Finset (Fin D.n)) :
    SimpleGraph (Frame c s) :=
  SimpleGraph.fromRel fun u v =>
    Wire D c u.val v.val ∨ ∃ i, u.val = B i ∧ v.val = A i

theorem base_edge (i : Fin D.n) :
    (frame D c s).Adj (fa c s i) (fb c s i) :=
  ⟨fun h => by have := congrArg Subtype.val h; simp [fa,fb,A,B] at this,
    .inr (.inr ⟨i,rfl,rfl⟩)⟩

private def project {n : ℕ} (c : Fin n → Bool) : Frame c ∅ → Post n
  | ⟨.inl i,_⟩ => .inl i
  | ⟨.inr (.inl i),_⟩ => .inr i
  | ⟨.inr (.inr (i,_,_)),p⟩ => False.elim (Finset.notMem_empty i p.1)

private theorem project_inj {n : ℕ} (c : Fin n → Bool) : Function.Injective (project c) := by
  have back (x : Frame c ∅) :
      (Sum.elim (fa c ∅) (fb c ∅)) (project c x) = x := by
    rcases x with ⟨i | i | ⟨j,k,v⟩,h⟩
    · rfl
    · rfl
    · exact (Finset.notMem_empty j h.1).elim
  exact Function.LeftInverse.injective back

private theorem project_edge {c : Fin D.n → Bool} {u v : Frame c ∅}
    (h : Wire D c u.val v.val ∨ ∃ i, u.val = B i ∧ v.val = A i) :
    (postGraph D).Adj (project c u) (project c v) := by
  obtain ⟨u,hu⟩ := u
  obtain ⟨v,hv⟩ := v
  dsimp only at h
  rcases h with e | ⟨i,rfl,rfl⟩
  · cases e with
    | route i j arc =>
      exact ⟨by simp [project,B,A], .inl ⟨i,j,rfl,rfl,.inr arc⟩⟩
    | entrance i _ _ _ _ => exact (Finset.notMem_empty i hv.1).elim
    | exit i _ _ _ => exact (Finset.notMem_empty i hv.1).elim
    | tree i _ _ _ _ => exact (Finset.notMem_empty i hv.1).elim
  · exact ⟨by simp [project,B,A], .inl ⟨i,i,rfl,rfl,.inl rfl⟩⟩

def start_drawing (p : StraightLineDrawing (postGraph D)) (c : Fin D.n → Bool) :
    StraightLineDrawing (frame D c ∅) := by
  apply drawVia p (project c) (project_inj c)
  intro u v e
  exact e.2.elim project_edge (fun w => (project_edge (u := v) (v := u) w).symm)

def boardVertex (D : Geography.Input) (c : Fin D.n → Bool) (u : ↥(live D c)) :
    Frame c Finset.univ := by
  refine ⟨u.val,?_⟩
  have p := (Finset.mem_filter.mp u.property).2
  rcases u with ⟨i | i | ⟨j,k,v⟩,_⟩
  · trivial
  · trivial
  · exact ⟨Finset.mem_univ _, p.2⟩

theorem finish_frame (h : IsPlanar (frame D c Finset.univ)) :
    IsPlanar (Core.boardGraph D c) := by
  apply planar_of_inclusion h (boardVertex D c) (fun _ _ e => Subtype.ext (congrArg (fun x : Frame c Finset.univ => x.val) e))
  intro u v e
  refine ⟨fun eq => e.1 (congrArg (fun x : Frame c Finset.univ => x.val) eq), ?_⟩
  rcases e.2 with w | w
  · exact .inl (.inl w)
  · exact .inr (.inl w)

end Assembly
end PAK.Geometry
