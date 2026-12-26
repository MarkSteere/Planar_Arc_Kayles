import PAK.Check

/-! A cut may release several parts of a tree. The checker validates that
the parts cover exactly the surviving vertices, are disjoint and have no
crossing edge. Only the parent entries need to be scanned for edges. -/
namespace PAK.Tree
open Data

def covered : List ℕ → Finset ℕ
  | [] => ∅
  | p :: ps => bits p ∪ covered ps

def Split (r : Row) : List ℕ → Prop
  | [] => True
  | p :: ps => Disjoint (bits p) (covered ps) ∧
    (∀ i ∈ bits p, ∀ j ∈ covered ps, ¬(graph r).Adj i j) ∧ Split r ps

namespace Partition

def unionMask : List ℕ → ℕ
  | [] => 0
  | p :: ps => p ||| unionMask ps

theorem bits_unionMask (ps : List ℕ) : bits (unionMask ps) = covered ps := by
  induction ps with
  | nil => ext i; simp [covered, unionMask]
  | cons p ps ih =>
    rw [covered, ← ih, unionMask]
    ext i
    simp only [Finset.mem_union, mem_bits, Nat.testBit_or, Bool.or_eq_true]
    grind

/-- For each parent entry, reject both directions across the partition. -/
def noCross (r : Row) (a b : ℕ) : Bool :=
  b == 0 || (r.parent.zipIdx.all fun e =>
    !(a.testBit e.1 && b.testBit (e.2+1) || b.testBit e.1 && a.testBit (e.2+1)))

private theorem noCross_link {r : Row} {a b i j : ℕ}
    (h : noCross r a b = true) (l : r.link i j) :
    ¬(a.testBit i && b.testBit j || b.testBit i && a.testBit j) = true := by
  rcases Bool.or_eq_true _ _ |>.mp h with hz | ha
  · have hb := eq_of_beq hz
    simp [hb]
  · have he : (i, j-1) ∈ r.parent.zipIdx := List.mem_zipIdx_iff_getElem?.mpr l.2
    have hn := List.all_eq_true.mp ha _ he
    simpa only [Nat.sub_add_cancel l.1, Bool.not_eq_true,
      Bool.not_eq_true'] using hn

private theorem noCross_sound {r : Row} {a b : ℕ} (h : noCross r a b = true) :
    ∀ i ∈ bits a, ∀ j ∈ bits b, ¬(graph r).Adj i j := by
  intro i hi j hj e
  have ha := (mem_bits.mp hi).2
  have hb := (mem_bits.mp hj).2
  rcases e.2 with f | f
  · exact noCross_link h f (by simp [ha, hb])
  · exact noCross_link h f (by simp [ha, hb])

def separated (r : Row) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    let t := unionMask ps
    (p &&& t == 0) && noCross r p t && separated r ps

theorem separated_sound {r : Row} {ps : List ℕ}
    (h : separated r ps = true) : Split r ps := by
  induction ps with
  | nil => exact True.intro
  | cons p ps ih =>
    simp only [separated, Bool.and_eq_true, beq_iff_eq] at h
    rw [Split, ← bits_unionMask]
    refine ⟨?_, noCross_sound h.1.2, ih h.2⟩
    apply Finset.disjoint_left.mpr
    intro i ha hb
    have hh : i ∈ bits (p &&& unionMask ps) :=
      (bits_and _ _).symm ▸ Finset.mem_inter.mpr ⟨ha, hb⟩
    simp [h.1.1] at hh

end Partition

def partsOK (r : Row) (ps : List ℕ) (m : ℕ) : Bool :=
  Partition.unionMask ps == m && Partition.separated r ps

theorem parts_sound {r : Row} {ps : List ℕ} {m : ℕ}
    (h : partsOK r ps m = true) : covered ps = bits m ∧ Split r ps := by
  simp only [partsOK, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨by rw [← h.1, Partition.bits_unionMask], Partition.separated_sound h.2⟩

end PAK.Tree
