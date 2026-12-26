import PAK.Subdivide

/-! The extension at a sink v adds a forced path v → a → b with the
reverse arc b → a. The original vertices move up two places. -/
namespace PAK.Sink
open Lax366914.Geography PAK.Subdivision

abbrev extend (D : Input) (v : Fin D.n) : Input where
  n := D.n + 2
  start := old D.start
  arc i j :=
    (∃ x y, D.arc x y ∧ i = old x ∧ j = old y) ∨
    (i = old v ∧ j = a D.n) ∨ (i = a D.n ∧ j = b D.n) ∨ (i = b D.n ∧ j = a D.n)

end PAK.Sink
