import PAK.Tree

/-! A certificate for the component of x after one or more cuts.
Orient a surviving part towards x. A strictly decreasing rank ensures that
following parents reaches x. The same orientation can witness every
intersection, which is needed when passing from a tree to its remnants. -/
namespace PAK.Tree
open Data

/-- Six bits per vertex for either a parent or a rank. -/
def slot6 (a i : ℕ) : ℕ := (a >>> (6 * i)) &&& 63

/-- No condition at x. At every other vertex, the parent lies one edge
away within the part and has strictly smaller rank. -/
def Rooted (r : Row) (parents ranks : ℕ) (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, i ≠ r.x →
    let j := slot6 parents i
    j ∈ s ∧ slot6 ranks j < slot6 ranks i ∧ (graph r).Adj j i

private def oriented (r : Row) (j i : ℕ) : Bool :=
  decide (0 < i ∧ r.parent[i-1]? = some j)

private def stepOK (r : Row) (parents ranks m i : ℕ) : Bool :=
  let j := slot6 parents i
  decide (j < 43) && m.testBit j && decide (slot6 ranks j < slot6 ranks i) &&
    (oriented r j i || oriented r i j)

/-- Each mask is interpreted on the same 43 slots as bits. -/
def rootOK (r : Row) (parents ranks m : ℕ) : Bool :=
  (List.range 43).all fun i =>
    !m.testBit i || i == r.x || stepOK r parents ranks m i

theorem root_sound {r : Row} {parents ranks m : ℕ}
    (h : rootOK r parents ranks m = true) : Rooted r parents ranks (bits m) := by
  intro i hi ne
  obtain ⟨bound, bit⟩ := mem_bits.mp hi
  have ok := List.all_eq_true.mp h i (List.mem_range.mpr bound)
  simp only [bit, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq, ne,
    false_or, stepOK, Bool.and_eq_true, decide_eq_true_eq, oriented] at ok
  obtain ⟨⟨⟨lt, hj⟩, drop⟩, edge⟩ := ok
  have diff : slot6 parents i ≠ i := by
    intro e
    rw [e] at drop
    exact Nat.lt_irrefl _ drop
  exact ⟨mem_bits.mpr ⟨lt, hj⟩, drop, diff, edge⟩

theorem root_inter {r : Row} {p d : ℕ} {s t : Finset ℕ}
    (hs : Rooted r p d s) (ht : Rooted r p d t) : Rooted r p d (s ∩ t) := by
  intro i hi ne
  obtain ⟨is, it⟩ := Finset.mem_inter.mp hi
  exact ⟨Finset.mem_inter.mpr ⟨(hs i is ne).1, (ht i it ne).1⟩, (hs i is ne).2⟩

/-- A rooted part containing x and separated from all other surviving
vertices is exactly the component of x. -/
theorem root_component {r : Row} {p d : ℕ} {s t u : Finset ℕ}
    (hr : Rooted r p d t) (hx : r.x ∈ t) (ht : t ⊆ s)
    (sep : ∀ i ∈ t, ∀ j ∈ s, (graph r).Adj i j → j ∈ t)
    (hc : IsComponent r s u) : u = t := by
  ext v
  rw [hc.2]
  constructor
  · intro hv
    induction hv with
    | root => exact hx
    | step _ edge alive ih => exact sep _ ih _ alive edge
  · intro hv
    induction eq : slot6 d v using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases h : v = r.x
      · subst v
        exact .root (ht hx)
      obtain ⟨parent, smaller, edge⟩ := hr v hv h
      rw [eq] at smaller
      exact .step (ih _ smaller _ parent rfl) edge (ht hv)

end PAK.Tree
