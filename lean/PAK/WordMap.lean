import PAK.Exact
import PAK.EncodingFacts

/-! A total word function witnessing all of the mathematical output
conditions. Classical choice fixes a board. Running time remains separate. -/
namespace PAK.Reduction
open Lax366914.Geography
open Lax783278.Encoding (Graph graphWord)
open Lax434930.PolynomialTime
open scoped Classical

def Result (D : Input) (H : Graph) : Prop :=
  Output D H ∧ 2 * H.vertices + 1109 ≤ 2003 * max (3 * D.n / 2) (D.n + 2) ∧ Correct D H

noncomputable def selected (D : Input) (h : Valid D) : Graph :=
  Classical.choose (exact_board D h)

theorem selected_spec (D : Input) (h : Valid D) : Result D (selected D h) :=
  Classical.choose_spec (exact_board D h)

def SourceCode (w : Word) : Prop := ∃ D, word D = w ∧ Valid D

noncomputable def paperWord (w : Word) : Word :=
  if h : SourceCode w then
    graphWord (selected (Classical.choose h) (Classical.choose_spec h).2)
  else []

theorem paperWord_eq (D : Input) (h : Valid D) :
    paperWord (word D) = graphWord (selected D h) := by
  have hw : SourceCode (word D) := ⟨D,rfl,h⟩
  rw [paperWord,dif_pos hw]
  have eq := Encoding.source_injective (Classical.choose_spec hw).1
  generalize_proofs hv
  congr 2

theorem word_spec (D : Input) (h : Valid D) :
    ∃ H : Graph, graphWord H = paperWord (word D) ∧ Output D H ∧ Target.Exact H ∧
      Lax783278.Grundy.value H.graph Finset.univ = value D ∧
      (Winning D ↔ Lax783278.ArcKayles.Winning H.graph Finset.univ) := by
  obtain ⟨op,_,ok⟩ := selected_spec D h
  exact ⟨_,(paperWord_eq D h).symm,op,ok⟩

/-- Even for the adjacency matrix encoding the output length grows at most
linearly in the input length. No machine step count is asserted here. -/
theorem word_length (w : Word) : (paperWord w).length ≤ 2003^2 * w.length := by
  by_cases hw : SourceCode w
  · obtain ⟨D,rfl,h⟩ := hw
    rw [paperWord_eq D h, Encoding.graph_length, Encoding.source_length]
    let m := (selected D h).vertices
    have bound : 2 * m + 1109 ≤ 2003 * max (3 * D.n / 2) (D.n + 2) :=
      (selected_spec D h).2.1
    have le : m+1 ≤ 2003 * (D.n+1) := by omega
    calc
      m + 1 + m*m ≤ (m+1)*(m+1) := by rw [Nat.mul_add,Nat.add_mul]; omega
      _ ≤ (2003 * (D.n+1))*(2003 * (D.n+1)) := Nat.mul_le_mul le le
      _ = 2003^2 * (D.n + 1 + D.n + D.n * D.n) := by
        rw [Nat.mul_mul_mul_comm, pow_two]
        congr 1
        rw [Nat.mul_add,Nat.add_mul]
        omega
  · simp [paperWord,hw]

end PAK.Reduction
