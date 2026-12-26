import PAK.Program

/-! Claude Fable 5.2, Note 29, Final6.lean, part 1. The same function has
both guarantees. No restriction on the number of exits is needed here. -/
namespace PAK.Print
open Lax434930.PolynomialTime
open Lax783278.Encoding (Graph graphWord)

theorem one_function :
    ∃ f : Word → Word, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
      ∀ D : Lax366914.Geography.Input, Lax366914.Geography.Valid D →
        ∃ H : Graph, graphWord H = f (Lax366914.Geography.word D) ∧ PAK.Target.Exact H ∧
          Lax783278.Grundy.value H.graph Finset.univ = Lax366914.Geography.value D ∧
          (Lax366914.Geography.Winning D ↔ Lax783278.ArcKayles.Winning H.graph Finset.univ) :=
  ⟨transform, time, exact_output⟩

end PAK.Print
