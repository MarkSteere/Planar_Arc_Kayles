import Lax366914Proofs.SG

/-!
Arc Kayles on surviving vertices, using the game and Grundy definitions of Lax783278.
Represent each legal move by a vertex of a conflict graph. Both orientations of an
edge are retained, as in the definition of moves. They conflict with one another.
The argument does not require the conflict graph to be planar.
-/
namespace PAK
open Lax783278 ArcKayles Grundy
open Lax366914
open Lax366914Proofs
open scoped Classical

variable {V : Type}

def touch (e f : V × V) : Prop :=
  e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2

def conflict (V : Type) : SimpleGraph (V × V) where
  Adj e f := e ≠ f ∧ touch e f
  symm := by
    constructor
    rintro e f ⟨hne, ht⟩
    refine ⟨hne.symm, ?_⟩
    unfold touch at *
    grind
  loopless := by
    constructor
    exact fun _ h => h.1 rfl

variable [DecidableEq V] (G : SimpleGraph V)

omit [DecidableEq V] in
theorem mem_moves {S : Finset V} {e : V × V} :
    e ∈ moves G S ↔ e.1 ∈ S ∧ e.2 ∈ S ∧ G.Adj e.1 e.2 := by
  simp [moves, and_assoc]

/-- Exactly the incident edges disappear, including the chosen pair itself. -/
theorem move_eq (S : Finset V) (e : V × V) :
    moves G (remove S e.1 e.2) =
      NodeKayles.move (conflict V) (moves G S) e := by
  ext f
  simp only [NodeKayles.move, Finset.mem_filter, mem_moves]
  simp only [remove, Finset.mem_erase, conflict, touch]
  grind

theorem smaller {S : Finset V} {e : V × V} (he : e ∈ moves G S) :
    (remove S e.1 e.2).card < S.card :=
  lt_of_le_of_lt (Finset.card_le_card (Finset.erase_subset _ _))
    (Finset.card_erase_lt_of_mem ((mem_moves G).mp he).1)

/-- The horizon need only bound the number of vertices. There may be far
more ordered moves than vertices. -/
theorem valueAfter_eq (r : ℕ) (S : Finset V) (h : S.card ≤ r) :
    valueAfter G r S = NodeKayles.value (conflict V) (moves G S) := by
  induction r generalizing S with
  | zero =>
    have hs := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    subst S
    rw [valueAfter, SG.value_eq_mex]
    symm
    apply SG.mex_eq
    · simp [NodeKayles.options, moves]
    · simp
  | succ r ih =>
    rw [valueAfter, SG.value_eq_mex]
    apply congrArg mex
    apply Finset.image_congr
    intro e he
    dsimp only
    rw [ih _ (Nat.le_of_lt_succ (lt_of_lt_of_le (smaller G he) h)), move_eq]

theorem value_eq_node (S : Finset V) :
    value G S = NodeKayles.value (conflict V) (moves G S) :=
  valueAfter_eq G S.card S le_rfl

theorem winningAfter_eq (r : ℕ) (S : Finset V) :
    WinningAfter G r S ↔ NodeKayles.WinningAfter (conflict V) r (moves G S) := by
  induction r generalizing S with
  | zero => rfl
  | succ r ih =>
    simp only [WinningAfter, NodeKayles.WinningAfter, ih, move_eq]

theorem winning_iff (S : Finset V) : Winning G S ↔ value G S ≠ 0 := by
  have win (r : ℕ) (T : Finset V) : WinningAfter G r T ↔ valueAfter G r T ≠ 0 := by
    induction r generalizing T with
    | zero => simp [WinningAfter, valueAfter]
    | succ r ih =>
      rw [WinningAfter, valueAfter, SG.mex_ne_zero_iff, Finset.mem_image]
      simp only [ih, ne_eq, not_not]
  exact win S.card S

theorem winning_eq_node (S : Finset V) :
    Winning G S ↔ NodeKayles.Winning (conflict V) (moves G S) := by
  rw [winning_iff, value_eq_node, SG.winning_iff]

theorem recurrence (S : Finset V) :
    value G S = mex ((moves G S).image fun e => value G (remove S e.1 e.2)) := by
  simp only [value_eq_node, move_eq]
  exact SG.value_eq_mex _ _

theorem excludes {S : Finset V} {e : V × V} (he : e ∈ moves G S) :
    value G (remove S e.1 e.2) ≠ value G S := by
  rw [value_eq_node, value_eq_node, move_eq]
  exact SG.value_ne _ _ _ he

theorem reaches {S : Finset V} {t : ℕ} (ht : t < value G S) :
    ∃ e ∈ moves G S, value G (remove S e.1 e.2) = t := by
  rw [recurrence] at ht
  exact Finset.mem_image.mp (SG.mem_of_lt_mex ht)

/-- No edges join the two parts. Isolated vertices are permitted. -/
theorem independent (S T : Finset V) (hd : Disjoint S T)
    (ha : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) :
    value G (S ∪ T) = value G S ^^^ value G T := by
  have cover : moves G (S ∪ T) = moves G S ∪ moves G T := by
    ext e
    simp only [Finset.mem_union, mem_moves]
    have h1 := ha e.1
    have h2 := ha e.2
    have h3 : G.Adj e.1 e.2 → G.Adj e.2 e.1 := SimpleGraph.Adj.symm
    grind
  have sep (e) (he : e ∈ moves G S) (f) (hf : f ∈ moves G T) : ¬ touch e f := by
    obtain ⟨h₁, h₂, _⟩ := (mem_moves G).mp he
    obtain ⟨h₃, h₄, _⟩ := (mem_moves G).mp hf
    have hd' := Finset.disjoint_left.mp hd
    unfold touch
    grind
  rw [value_eq_node, value_eq_node, value_eq_node, cover]
  exact SG.value_union _ _ _
    (Finset.disjoint_left.mpr fun {e} he hf => sep e he e hf (.inl rfl))
    (fun e he f hf ha' => sep e he f hf ha'.2)

end PAK
