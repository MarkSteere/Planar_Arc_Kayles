import PAK.Exits

/- Generated from data/trees.txt by data/make_rows.py. An entry of parent at
position k gives the parent of vertex k+1. The root is vertex 0. -/
namespace PAK.Data

structure Row where
  parent : List ℕ
  x : ℕ
  ys : List (Option ℕ)
  colors : List Bool

def Row.n (r : Row) := r.parent.length + 1
def Row.color (r : Row) (v : ℕ) := r.colors[v]?.getD false
def Row.mark (r : Row) (v : ℕ) : Prop := v = r.x ∨ some v ∈ r.ys
def Row.link (r : Row) (u v : ℕ) : Prop :=
  0 < v ∧ r.parent[v-1]? = some u

def row : ℕ → ℕ → Row
  | 4, 8 => ⟨[0, 0, 2, 3, 4, 0, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 15, 17, 18, 19], 10, [],
      [false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false]⟩
  | 4, 9 => ⟨[0, 1, 0, 3, 4, 5, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 15, 17], 15, [],
      [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true]⟩
  | 4, 10 => ⟨[0, 1, 0, 3, 4, 5, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 15, 17], 17, [],
      [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true]⟩
  | 4, 11 => ⟨[0, 0, 2, 3, 4, 0, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 15, 17, 18, 19], 14, [],
      [false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false]⟩
  | 4, 12 => ⟨[0, 0, 2, 3, 4, 0, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 15, 17, 18, 19], 19, [],
      [false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false]⟩
  | 4, 13 => ⟨[0, 1, 0, 3, 4, 5, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 15, 17], 1, [],
      [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true]⟩
  | 4, 14 => ⟨[0, 0, 2, 3, 4, 0, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 15, 17, 18, 19], 20, [],
      [false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false]⟩
  | 4, 15 => ⟨[0, 1, 0, 3, 4, 5, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 15, 17], 14, [],
      [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true]⟩
  | 8, 4 => ⟨[0, 0, 2, 3, 4, 5, 5, 7, 5, 9, 10, 11, 9, 13, 14, 14, 16, 9, 18, 19, 20, 21, 21, 23], 1, [],
      [false, true, true, false, true, false, true, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true]⟩
  | 8, 5 => ⟨[0, 0, 2, 3, 4, 5, 5, 7, 5, 9, 10, 11, 9, 13, 14, 14, 16, 9, 18, 19, 20, 21, 21, 23, 2, 6], 0, [],
      [false, true, true, false, true, false, true, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false]⟩
  | 8, 6 => ⟨[0, 0, 2, 3, 4, 5, 5, 7, 5, 9, 10, 11, 9, 13, 14, 14, 16, 9, 18, 19, 20, 21, 21, 23], 11, [],
      [false, true, true, false, true, false, true, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true]⟩
  | 8, 7 => ⟨[0, 0, 2, 3, 4, 5, 5, 7, 5, 9, 10, 11, 9, 13, 14, 14, 16, 9, 18, 19, 20, 21, 21, 23, 2, 6], 11, [],
      [false, true, true, false, true, false, true, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false]⟩
  | 8, 12 => ⟨[0, 0, 2, 3, 4, 5, 5, 7, 5, 9, 10, 11, 9, 13, 14, 14, 16, 9, 18, 19, 20, 21, 21, 23], 2, [],
      [false, true, true, false, true, false, true, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true]⟩
  | 8, 13 => ⟨[0, 0, 2, 3, 4, 5, 5, 7, 5, 9, 10, 11, 9, 13, 14, 14, 16, 9, 18, 19, 20, 21, 21, 23], 0, [],
      [false, true, true, false, true, false, true, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true]⟩
  | 8, 14 => ⟨[0, 0, 2, 3, 4, 5, 5, 7, 5, 9, 10, 11, 9, 13, 14, 14, 16, 9, 18, 19, 20, 21, 21, 23], 4, [],
      [false, true, true, false, true, false, true, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true]⟩
  | 8, 15 => ⟨[0, 0, 2, 3, 4, 5, 5, 7, 5, 9, 10, 11, 9, 13, 14, 14, 16, 9, 18, 19, 20, 21, 21, 23, 2, 6], 3, [],
      [false, true, true, false, true, false, true, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false]⟩
  | 4, 0 => ⟨[0, 0, 2, 3, 4, 5, 6, 7, 7, 9, 10, 11, 12, 13, 14, 15, 14, 17, 18, 19, 20, 0, 22, 23, 24, 24, 26, 27, 26, 29, 30, 31, 31, 33, 34, 35, 36, 37, 38, 39], 21, [some 40, some 31, some 1, none],
      [false, true, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true]⟩
  | 4, 1 => ⟨[0, 1, 2, 3, 4, 5, 5, 7, 8, 9, 10, 11, 12, 13, 14, 14, 16, 17, 18, 19, 0, 21, 21, 23, 23, 25, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], 20, [some 41, some 22, none, some 31],
      [false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true]⟩
  | 4, 2 => ⟨[0, 1, 1, 3, 0, 5, 5, 7, 8, 9, 10, 11, 12, 13, 14, 0, 16, 17, 18, 19, 20, 21, 21, 23, 19, 25, 25, 27, 28, 29, 30, 31], 15, [some 21, none, some 2, some 31],
      [false, true, false, false, true, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true]⟩
  | 4, 3 => ⟨[0, 0, 2, 3, 4, 5, 6, 7, 6, 9, 10, 11, 12, 13, 0, 15, 16, 17, 18, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 24, 30, 31, 32, 33, 34, 35, 36, 37, 38], 14, [none, some 28, some 33, some 20],
      [false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true]⟩
  | 8, 0 => ⟨[0, 1, 2, 3, 4, 5, 5, 7, 8, 9, 4, 11, 12, 13, 13, 15, 0, 17, 18, 19, 17, 21, 22, 23, 24, 22, 26, 27, 28, 29, 30, 29, 32, 33], 2, [some 18, some 9, some 32, none],
      [false, true, false, true, false, true, false, false, true, false, true, true, false, true, false, false, true, true, false, true, false, false, true, false, true, false, false, true, false, true, false, true, false, true, false]⟩
  | 8, 1 => ⟨[0, 0, 2, 0, 4, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 16, 17, 17, 19, 16, 21, 22, 23, 21, 25, 26, 27, 28, 29, 30, 31], 18, [some 29, some 13, none, some 4],
      [false, true, true, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false, true, false, true, true, false, true, false, true, false, true, false]⟩
  | 8, 2 => ⟨[0, 1, 2, 3, 4, 2, 6, 7, 8, 9, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 0, 23, 24, 25, 25, 27, 28, 29, 30, 28, 32, 33, 34, 35, 36], 0, [some 7, none, some 26, some 17],
      [false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, false, true, false, true, false, true]⟩
  | 8, 3 => ⟨[0, 1, 2, 3, 4, 4, 6, 7, 8, 9, 10, 11, 12, 11, 14, 15, 0, 17, 18, 19, 19, 21, 22, 23, 24, 22, 26, 27, 27, 29, 30, 31, 32, 33], 1, [none, some 5, some 19, some 32],
      [false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, true]⟩
  | _, _ => ⟨[], 0, [], [false]⟩

end PAK.Data
