import Lax366914.Geography
import Lax783278Proofs.GraphValidationCode

/-! Reading the three parts of the frozen Geography encoding. In particular
the matrix is directed and the diagonal entries are allowed to be true. -/
namespace Lax366914Proofs.GeoMem

open Lax366914.Geography
open Lax783278Proofs Lax783278Proofs.DepthFirst
open Lax434930.PolynomialTime
open scoped Classical

noncomputable def rows (G : Input) : List (Finset (Fin G.n)) :=
  (List.finRange G.n).map fun u => Finset.univ.filter (G.arc u)

theorem rows_length (G : Input) : (rows G).length = G.n := by simp [rows]

theorem word_rows (G : Input) :
    word G = List.replicate G.n true ++ false ::
      (clauseBits {G.start} ++ (rows G).flatMap clauseBits) := by
  simp [word, rows, clauseBits, List.flatMap_map, List.append_assoc]

theorem width_word (G : Input) : inputVars (word G) = G.n := by
  rw [inputVars, word_rows, takeWhile_unary_prefix, List.length_replicate]

theorem suffix_word (G : Input) :
    afterVars (word G) = clauseBits {G.start} ++ (rows G).flatMap clauseBits := by
  rw [afterVars, width_word, word_rows, drop_unary]

theorem bit_append_shift (x y : Word) (k i : ℕ) (hx : x.length = k) :
    bit (x ++ y) (k + i) = bit y i := by
  unfold bit
  rw [List.getElem?_append_right (by omega), hx, Nat.add_sub_cancel_left]

theorem word_bit (G : Input) (i : ℕ) :
    bit (word G) (G.n + 1 + i) =
      bit (clauseBits {G.start} ++ (rows G).flatMap clauseBits) i := by
  rw [word_rows]
  have he : List.replicate G.n true ++ false ::
      (clauseBits {G.start} ++ (rows G).flatMap clauseBits) =
      (List.replicate G.n true ++ [false]) ++
        (clauseBits {G.start} ++ (rows G).flatMap clauseBits) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [he]
  exact bit_append_shift _ _ _ _ (by simp)

theorem startBit (G : Input) (j : Fin G.n) :
    bit (word G) (G.n + 1 + j.val) = decide (j = G.start) := by
  rw [word_bit, clauseBits_bit]
  simp

theorem arcBit (G : Input) (u v : Fin G.n) :
    bit (word G) (G.n + 1 + (G.n + (u.val * G.n + v.val))) = decide (G.arc u v) := by
  rw [word_bit, bit_append_shift _ _ _ _ (clauseBits_length _),
    matrix_bit _ (rows_length G)]
  simp [matrixRow, rows, u.isLt]

end Lax366914Proofs.GeoMem
