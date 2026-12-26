import PAK.Words

/-! The two adjacency-matrix encodings are unambiguous. Their lengths
include the unary size header and, for Geography, the starting marker. -/
namespace PAK.Encoding
open Lax366914.Geography (Input word)
open Lax783278.Encoding (Graph graphWord)
open scoped Classical

private theorem header {n m : ℕ} {s t : List Bool}
    (h : List.replicate n true ++ false :: s = List.replicate m true ++ false :: t) :
    n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => simp [List.replicate_succ] at h
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at h
    | succ m =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      exact congrArg Nat.succ (ih h)

private noncomputable def rows {n : ℕ} (a : Fin n → Fin n → Prop) (s : List (Fin n)) :=
  s.flatMap fun u => (List.finRange n).map fun v => decide (a u v)

private theorem rows_length {n : ℕ} (a : Fin n → Fin n → Prop) (s : List (Fin n)) :
    (rows a s).length = s.length * n := by
  induction s with
  | nil => simp [rows]
  | cons x s ih =>
    unfold rows at ih ⊢
    simp only [List.flatMap_cons, List.length_append, List.length_map,
      List.length_finRange, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem rows_eq {n : ℕ} {a b : Fin n → Fin n → Prop}
    {s : List (Fin n)} (h : rows a s = rows b s) :
    ∀ i ∈ s, ∀ j, a i j = b i j := by
  induction s with
  | nil => simp
  | cons x s ih =>
    simp only [rows, List.flatMap_cons] at h
    obtain ⟨head,tail⟩ := List.append_inj h (by simp only [List.length_map])
    intro i hi j
    rcases List.mem_cons.mp hi with rfl|hi
    · exact propext (decide_eq_decide.mp (List.map_inj_left.mp head j (List.mem_finRange j)))
    · exact ih tail i hi j

private theorem matrix {n : ℕ} {a b : Fin n → Fin n → Prop}
    (h : rows a (List.finRange n) = rows b (List.finRange n)) : a = b :=
  funext fun i => funext (rows_eq h i (List.mem_finRange i))

theorem source_injective : Function.Injective word := by
  rintro ⟨n,a,x⟩ ⟨m,b,y⟩ eq
  simp only [word, List.append_assoc, List.singleton_append] at eq
  have nm : n = m := header eq
  subst m
  have suffix := (List.cons.inj (List.append_cancel_left eq)).2
  obtain ⟨mark,mat⟩ := List.append_inj suffix (by simp only [List.length_map])
  have xy : x = y := (decide_eq_decide.mp
    (List.map_inj_left.mp mark x (List.mem_finRange x))).mp rfl
  have ab : a = b := matrix mat
  rw [xy,ab]

theorem graph_injective : Function.Injective graphWord := by
  rintro ⟨n,G⟩ ⟨m,H⟩ eq
  simp only [graphWord, List.append_assoc, List.singleton_append] at eq
  have nm : n = m := header eq
  subst m
  have mat := (List.cons.inj (List.append_cancel_left eq)).2
  have gh : G = H := SimpleGraph.ext (matrix mat)
  rw [gh]

theorem source_length (D : Input) :
    (word D).length = D.n + 1 + D.n + D.n * D.n := by
  have len := rows_length D.arc (List.finRange D.n)
  simp only [rows, List.length_finRange] at len
  simp only [word, List.length_append, List.length_replicate, List.length_singleton,
    List.length_map, List.length_finRange, len]

theorem graph_length (H : Graph) :
    (graphWord H).length = H.vertices + 1 + H.vertices * H.vertices := by
  have len := rows_length H.graph.Adj (List.finRange H.vertices)
  simp only [rows, List.length_finRange] at len
  simp only [graphWord, List.length_append, List.length_replicate, List.length_singleton, len]

end PAK.Encoding
