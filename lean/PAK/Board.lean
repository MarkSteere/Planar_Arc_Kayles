import PAK.Posts
import PAK.Transfer
import PAK.Offsets

/-! A slot for the absent entrance at the start is kept outside the surviving set.
No assumptions on the shape of the trees are needed for these accounting laws. -/
namespace PAK
open Lax366914
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

structure Board (D : Geography.Input) (V : Type) where
  graph : SimpleGraph V
  a : Fin D.n → V
  b : Fin D.n → V
  injA : Function.Injective a
  injB : Function.Injective b
  apart : ∀ i j, a i ≠ b j
  route : ∀ i j, D.arc i j → graph.Adj (b i) (a j)
  label : Fin D.n → ℕ
  labels : ∀ i, label i = 4 ∨ label i = 8
  opposite : ∀ i j, D.arc i j → label i ≠ label j

namespace Board
variable {D : Geography.Input} {V : Type} [DecidableEq V] (L : Board D V)

def A (S : Finset V) := Finset.univ.filter fun i => L.a i ∈ S
def B (S : Finset V) := Finset.univ.filter fun i => L.b i ∈ S
def Outside (x : V) := ∀ i, x ≠ L.a i ∧ x ≠ L.b i
noncomputable def P (S : Finset V) := S.filter L.Outside

local instance : Std.Associative Nat.xor := ⟨Nat.xor_assoc⟩
local instance : Std.Commutative Nat.xor := ⟨Nat.xor_comm⟩

def charge (I : Finset (Fin D.n)) : ℕ := I.fold Nat.xor 0 L.label
def H (S : Finset V) : ℕ := L.charge (L.A S \ L.B S)
noncomputable def g (S : Finset V) := Posts.g D (L.A S) (L.B S)
noncomputable def forest (S : Finset V) := value L.graph (L.P S)
noncomputable def F (S : Finset V) := L.g S ^^^ L.forest S ^^^ L.H S

variable {S T : Finset V} {i j : Fin D.n} {x y : V}

@[simp] theorem mem_A : i ∈ L.A S ↔ L.a i ∈ S := by simp [A]
@[simp] theorem mem_B : i ∈ L.B S ↔ L.b i ∈ S := by simp [B]
omit [DecidableEq V] in
@[simp] theorem mem_P : x ∈ L.P S ↔ x ∈ S ∧ L.Outside x := by simp [P]

omit [DecidableEq V] in
theorem sub : L.P S ⊆ S := Finset.filter_subset _ _

omit [DecidableEq V] in
theorem charge_insert {I : Finset (Fin D.n)} (hi : i ∉ I) :
    L.charge (insert i I) = L.label i ^^^ L.charge I := Finset.fold_insert hi

omit [DecidableEq V] in
@[simp] theorem charge_empty : L.charge ∅ = 0 := Finset.fold_empty

omit [DecidableEq V] in
theorem charge_erase {I : Finset (Fin D.n)} (hi : i ∈ I) :
    L.charge (I.erase i) = L.charge I ^^^ L.label i := by
  have h := L.charge_insert (Finset.notMem_erase i I)
  rw [Finset.insert_erase hi] at h
  rw [h, Nat.xor_comm (L.label i), Nat.xor_xor_cancel_right]

theorem charge_zero (h : L.A S ⊆ L.B S) : L.H S = 0 := by
  rw [H, Finset.sdiff_eq_empty_iff_subset.mpr h, charge_empty]

theorem high (S : Finset V) : Offsets.High (L.H S) := by
  unfold H
  generalize L.A S \ L.B S = I
  induction I using Finset.induction_on with
  | empty => rw [charge_empty]; exact .inl rfl
  | @insert i I hi ih =>
    rw [L.charge_insert hi]
    have h := L.labels i
    exact Offsets.high_xor (by unfold Offsets.High; omega) ih

theorem external (S : Finset V) (i j : Fin D.n) :
    L.A (remove S (L.b i) (L.a j)) = (L.A S).erase j ∧
    L.B (remove S (L.b i) (L.a j)) = (L.B S).erase i ∧
    L.P (remove S (L.b i) (L.a j)) = L.P S := by
  constructor
  · ext k
    simp [remove, L.apart, L.injA.eq_iff]
  constructor
  · ext k
    simp [remove, (L.apart j k).symm, L.injB.eq_iff]
  · ext z
    simp only [mem_P, remove, Finset.mem_erase, Outside]
    grind

theorem entrance (S : Finset V) (i : Fin D.n) (hx : L.Outside x) :
    L.A (remove S (L.a i) x) = (L.A S).erase i ∧
    L.B (remove S (L.a i) x) = L.B S ∧
    L.P (remove S (L.a i) x) = (L.P S).erase x := by
  constructor
  · ext k
    simp [remove, (hx k).1.symm, L.injA.eq_iff]
  constructor
  · ext k
    simp [remove, (hx k).2.symm, (L.apart i k).symm]
  · ext z
    simp only [mem_P, remove, Finset.mem_erase, Outside]
    grind

theorem exit_spoke (S : Finset V) (i : Fin D.n) (hx : L.Outside x) :
    L.A (remove S (L.b i) x) = L.A S ∧
    L.B (remove S (L.b i) x) = (L.B S).erase i ∧
    L.P (remove S (L.b i) x) = (L.P S).erase x := by
  constructor
  · ext k
    simp [remove, (hx k).1.symm, L.apart]
  constructor
  · ext k
    simp [remove, (hx k).2.symm, L.injB.eq_iff]
  · ext z
    simp only [mem_P, remove, Finset.mem_erase, Outside]
    grind

theorem internal (S : Finset V) (hx : L.Outside x) (hy : L.Outside y) :
    L.A (remove S x y) = L.A S ∧
    L.B (remove S x y) = L.B S ∧
    L.P (remove S x y) = remove (L.P S) x y := by
  constructor
  · ext k
    simp [remove, (hx k).1.symm, (hy k).1.symm]
  constructor
  · ext k
    simp [remove, (hx k).2.symm, (hy k).2.symm]
  · ext z
    simp only [mem_P, remove, Finset.mem_erase, Outside]
    grind

theorem token {e : Geography.Edge D.n} (he : e ∈ Posts.choices D (L.A S) (L.B S)) :
    (L.b e.1, L.a e.2) ∈ moves L.graph S ∧
    L.H (remove S (L.b e.1) (L.a e.2)) = L.H S := by
  obtain ⟨hb, ha, hb', ha', harc⟩ := (Posts.mem_choices D).mp he
  obtain ⟨u, v, _⟩ := L.external S e.1 e.2
  refine ⟨(mem_moves _).mpr ⟨L.mem_B.mp hb, L.mem_A.mp ha', L.route _ _ harc⟩, ?_⟩
  rw [H, u, v, H]
  apply congrArg L.charge
  ext k
  simp only [Finset.mem_sdiff, Finset.mem_erase]
  grind

theorem lone (ha : i ∈ L.A S) (hb : i ∉ L.B S) (hx : L.Outside x) :
    L.g (remove S (L.a i) x) = L.g S ∧
    L.H (remove S (L.a i) x) = L.H S ^^^ L.label i := by
  obtain ⟨u, v, _⟩ := L.entrance S i hx
  constructor
  · rw [g, u, v, Posts.g_erase_entrance D hb]; rfl
  · have e : (L.A S).erase i \ L.B S = (L.A S \ L.B S).erase i := by
      ext k; simp [and_assoc]
    rw [H, u, v, e, L.charge_erase (Finset.mem_sdiff.mpr ⟨ha, hb⟩)]
    rfl

/-- T is a separate collection of pieces without posts, possibly empty. -/
def Separate (S T : Finset V) : Prop :=
  Disjoint S T ∧ (∀ x ∈ S, ∀ y ∈ T, ¬ L.graph.Adj x y) ∧ (∀ y ∈ T, L.Outside y)

theorem detach (h : L.Separate S T) :
    L.F (S ∪ T) = L.F S ^^^ value L.graph T := by
  obtain ⟨hd, hed, ht⟩ := h
  have a₁ : L.A (S ∪ T) = L.A S := by
    ext k
    have h : L.a k ∉ T := fun h => (ht _ h k).1 rfl
    simp [h]
  have b₁ : L.B (S ∪ T) = L.B S := by
    ext k
    have h : L.b k ∉ T := fun h => (ht _ h k).2 rfl
    simp [h]
  have p₁ : L.P (S ∪ T) = L.P S ∪ T := by
    ext x
    simp only [mem_P, Finset.mem_union]
    grind
  unfold F g H forest
  rw [a₁, b₁, p₁, independent L.graph (L.P S) T (hd.mono_left L.sub)
    (fun x hx => hed x (L.sub hx))]
  simp only [Nat.xor_assoc, Nat.xor_left_comm, Nat.xor_comm]

end Board
end PAK
