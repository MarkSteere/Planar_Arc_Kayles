import PAK.Winner
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Number of vertices on the live Arc Kayles board

The ambient slots carry padding. Count only occupied slots, retaining the
actual omissions at the start. Flipping both colors gives a second board.
Their total order depends only on the number of source vertices.
-/

namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open scoped Classical

private theorem slot_sum {n : ℕ} (hn : n ≤ 43) :
    ∑ v : Fin 43, (if v.val < n then 1 else (0 : ℕ)) = n := by
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  refine Eq.trans ?_ (Finset.card_range n)
  apply Finset.card_bij (fun v _ => v.val)
  · exact fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  · exact fun _ _ _ _ h => Fin.ext h
  · intro v hv
    have h := Finset.mem_range.mp hv
    exact ⟨⟨v,h.trans_le hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩, rfl⟩

variable (D : Geography.Input) (c : Fin D.n → Bool)

private theorem limb_sum (i : Fin D.n) :
    (∑ k : Fin 38, ∑ v : Fin 43, if present D c (limb i k v) then 1 else 0) =
      ((copies (i == D.start)).map fun k => (copy (lab c i) k).n).sum := by
  have nodup : (copies (i == D.start)).Nodup := (List.nodup_finRange _).filter _
  rw [← List.sum_toFinset _ nodup, copies, List.toFinset_filter, List.toFinset_finRange,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hh := label_cases c i
  have card := slot_sum (n := (copy (lab c i) k).n) (row_spec hh (valid_index hh k)).1
  by_cases hi : i = D.start
  · by_cases hk : 24 ≤ k.val
    · simpa [limb,present,hi,hk] using card
    · simp [limb,present,hi,hk]
  · simpa [limb,present,hi] using card

/-- Exact order of the graph on which `board_correct` is stated. -/
theorem board_size :
    Fintype.card ↥(live D c) = ∑ i, vertices (lab c i) (i == D.start) := by
  rw [Fintype.card_coe, live, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Nat.add_assoc, vertices, ← limb_sum D c i]
  apply congrArg (· + _)
  by_cases hi : i = D.start <;> simp [present,hi]

/-- Bounds for either labeling, taking into account the smaller start site. -/
theorem board_size_bounds :
    937 * (D.n - 1) + 447 ≤ Fintype.card ↥(live D c) ∧
    Fintype.card ↥(live D c) ≤ 1066 * (D.n - 1) + 456 := by
  obtain ⟨a,b,d,e⟩ := sizes
  let f (i : Fin D.n) := vertices (lab c i) (i == D.start)
  let s := Finset.univ.erase D.start
  have start : 447 ≤ f D.start ∧ f D.start ≤ 456 := by
    simp only [f,beq_self_eq_true]
    rcases label_cases c D.start with h|h <;> rw [h] <;> omega
  have other (i) (hi : i ∈ s) : 937 ≤ f i ∧ f i ≤ 1066 := by
    have ne := (Finset.mem_erase.mp hi).1
    simp only [f,beq_eq_false_iff_ne.mpr ne]
    rcases label_cases c i with h|h <;> rw [h] <;> omega
  have lo : (∑ _ ∈ s, 937) ≤ ∑ i ∈ s, f i := Finset.sum_le_sum fun i h => (other i h).1
  have hi : (∑ i ∈ s, f i) ≤ ∑ _ ∈ s, 1066 := Finset.sum_le_sum fun i h => (other i h).2
  have card : s.card = D.n - 1 := by simp [s]
  rw [Finset.sum_const, card, smul_eq_mul, Nat.mul_comm] at lo hi
  rw [board_size, ← Finset.sum_erase_add _ f (Finset.mem_univ D.start)]
  exact ⟨Nat.add_le_add lo start.1, Nat.add_le_add hi start.2⟩

/-- The start contributes 903 across the two choices, and every other
site contributes 2003. -/
theorem board_size_pair :
    Fintype.card ↥(live D c) + Fintype.card ↥(live D (fun i => !(c i))) =
      2003 * D.n - 1100 := by
  obtain ⟨a,b,d,e⟩ := sizes
  rw [board_size, board_size, ← Finset.sum_add_distrib,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ D.start)]
  have other (i) (hi : i ∈ Finset.univ.erase D.start) :
      vertices (lab c i) (i == D.start) +
      vertices (lab (fun j => !(c j)) i) (i == D.start) = 2003 := by
    have ne := (Finset.mem_erase.mp hi).1
    cases col : c i <;> simp [lab, beq_eq_false_iff_ne.mpr ne, col, d, e]
  have start : vertices (lab c D.start) (D.start == D.start) +
      vertices (lab (fun j => !(c j)) D.start) (D.start == D.start) = 903 := by
    cases col : c D.start <;> simp [lab, col, a, b]
  rw [Finset.sum_congr rfl other, start, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have pos := D.start.isLt
  omega

/-- Some choice of the two color names achieves the averaged size bound. -/
theorem exists_small_board (hb : ∃ c, Geography.Bipartition D c) :
    ∃ c, Geography.Bipartition D c ∧ Fintype.card ↥(live D c) ≤ 2003 * D.n / 2 - 550 := by
  obtain ⟨c,hc⟩ := hb
  by_cases h : Fintype.card ↥(live D c) ≤ 2003 * D.n / 2 - 550
  · exact ⟨c,hc,h⟩
  refine ⟨fun i => !(c i), ?_, ?_⟩
  · intro i j hij
    simpa using hc i j hij
  · have := board_size_pair D c
    omega

section SubdivisionSizes
open PAK.Subdivision

/-- Extending a coloring over one subdivision adds one non-start site
of each label. The contribution is independent of the original coloring. -/
theorem splitArc_board_size (u v : Fin D.n) (ne : c u ≠ c v) :
    Fintype.card ↥(live (splitArc D u v) (extendColors D u v c)) =
      Fintype.card ↥(live D c) + 2003 := by
  rw [board_size, board_size, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have sum :
      (∑ i : Fin D.n, vertices (lab (extendColors D u v c) i.succ.succ)
        (i.succ.succ == (splitArc D u v).start)) =
      ∑ i, vertices (lab c i) (i == D.start) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have eq : (i.succ.succ == (splitArc D u v).start) = (i == D.start) := by
      apply Bool.eq_iff_iff.mpr
      simp [old]
    rw [eq]
    rfl
  rw [sum, ← Nat.add_assoc, Nat.add_comm _ (∑ i, vertices (lab c i) (i == D.start))]
  apply congrArg (_ + ·)
  have left : 0 ≠ (splitArc D u v).start := (Fin.succ_ne_zero D.start.succ).symm
  have right : (0 : Fin (D.n + 1)).succ ≠ (splitArc D u v).start :=
    fun e => Fin.succ_ne_zero D.start (Fin.succ_inj.mp e.symm)
  rw [beq_eq_false_iff_ne.mpr left, beq_eq_false_iff_ne.mpr right]
  obtain ⟨_,_,d,e⟩ := sizes
  change vertices (lab c u) false + vertices (lab c v) false = 2003
  cases a : c u <;> cases b : c v <;> simp_all [lab]

/-- Exact order after a list of subdivisions, with a bipartition extending
the chosen colors. The arcs may have arbitrary indegrees. -/
theorem splitList_board_size (es : List (Geography.Edge D.n))
    (hc : Geography.Bipartition D c) (hn : es.Nodup) (he : ∀ e ∈ es, D.arc e.1 e.2) :
    ∃ b, Geography.Bipartition (splitList D es) b ∧
      Fintype.card ↥(live (splitList D es) b) =
        Fintype.card ↥(live D c) + 2003 * es.length := by
  induction D, es using splitList.induct with
  | case1 D =>
    rw [splitList]
    exact ⟨c,hc,by simp⟩
  | case2 D e rest ih =>
    rw [List.map_subtype (g := Prod.map (@old D.n) (@old D.n)) (fun _ _ => rfl),
      List.unattach_attach] at ih
    have h := he e (List.mem_cons_self ..)
    obtain ⟨hn',hn⟩ := List.nodup_cons.mp hn
    have inj : Function.Injective (@old D.n) := fun _ _ g => by simpa [old] using g
    have hr : ∀ f ∈ rest.map (Prod.map old old),
        (splitArc D e.1 e.2).arc f.1 f.2 := by
      intro f hf
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
      refine .inl ⟨j.1,j.2,he j (List.mem_cons_of_mem _ hj),?_,rfl,rfl⟩
      exact fun p => hn' ((Prod.ext p.1 p.2 : j = e) ▸ hj)
    obtain ⟨b,hb,card⟩ := ih _ (bipartition _ _ _ h c hc) (hn.map (inj.prodMap inj)) hr
    rw [splitList]
    refine ⟨b,hb,?_⟩
    rw [card, splitArc_board_size _ _ _ _ (hc _ _ h), List.length_map, List.length_cons]
    omega

/-- Each selected arc contributes two at its tail and one at its head.
A vertex receiving a contribution as a head has outdegree at most one.
All other vertices contribute only as tails. -/
theorem subdivision_count (es : List (Geography.Edge D.n))
    (hd : Degrees D) (hn : es.Nodup)
    (he : ∀ e ∈ es, D.arc e.1 e.2 ∧ Geography.indegree D e.2 = 2) :
    3 * es.length ≤ 4 * D.n := by
  let count (f : Geography.Edge D.n → Fin D.n) (i : Fin D.n) :=
    (es.toFinset.filter fun e => f e = i).card
  have total (f) : ∑ i, count f i = es.length := by
    unfold count
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp [List.toFinset_card_of_nodup hn]
  have local_bound (i : Fin D.n) :
      count Prod.fst i + count Prod.fst i + count Prod.snd i ≤ 4 := by
    have out : count Prod.fst i ≤ Geography.outdegree D i := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro e h
        obtain ⟨mem,eq⟩ := Finset.mem_filter.mp h
        rw [← eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(he e (List.mem_toFinset.mp mem)).1⟩
      · intro a ha b hb eq
        exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) eq
    have into : count Prod.snd i ≤ Geography.indegree D i := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro e h
        obtain ⟨mem,eq⟩ := Finset.mem_filter.mp h
        rw [← eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(he e (List.mem_toFinset.mp mem)).1⟩
      · intro a ha b hb eq
        exact Prod.ext eq ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    obtain ⟨_,hout,hall⟩ := hd.2 i
    by_cases h : 0 < count Prod.snd i
    · obtain ⟨e,mem⟩ := Finset.card_pos.mp h
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp mem
      have hi : Geography.indegree D i = 2 := eq ▸ (he e (List.mem_toFinset.mp mem)).2
      omega
    · omega
  have bound : ∑ i, (count Prod.fst i + count Prod.fst i + count Prod.snd i) ≤
      ∑ _ : Fin D.n, 4 := Finset.sum_le_sum fun i _ => local_bound i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, total, total,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at bound
  omega

/-- A linear bound in the original source order, valid for every eligible
list of distinct arcs. The first bound also records the actual list length. -/
theorem exists_small_prepared_board (es : List (Geography.Edge D.n))
    (hd : Degrees D) (hb : ∃ c, Geography.Bipartition D c) (hn : es.Nodup)
    (he : ∀ e ∈ es, D.arc e.1 e.2 ∧ Geography.indegree D e.2 = 2) :
    ∃ b, Geography.Bipartition (splitList D es) b ∧
      Fintype.card ↥(live (splitList D es) b) ≤ 2003 * (D.n + 2 * es.length) / 2 - 550 ∧
      Fintype.card ↥(live (splitList D es) b) ≤ 22033 * D.n / 6 - 550 := by
  obtain ⟨c,hc,small⟩ := exists_small_board D hb
  obtain ⟨b,hb,card⟩ := splitList_board_size D c es hc hn (fun e h => (he e h).1)
  have count := subdivision_count D es hd hn he
  have pos := D.start.isLt
  refine ⟨b,hb,?_⟩
  rw [card]
  omega

end SubdivisionSizes
end PAK.Core
