import Lax366914.LichtensteinSipser
import Lax512824.Hardness

-- Connecting proof.  It derives the Geography hardness statement of this submission from the
-- hardness theorem of the submission lax-512824.
-- The concept package Lax512824 of that submission has two modules, Lax512824.Geography and
-- Lax512824.Hardness.  Each definition there has the same body as the definition of the same
-- name in Lax366914.Geography or Lax366914.LichtensteinSipser.
-- The Input of Lax512824 is a separate structure with the same three fields, so a digraph is
-- carried over field by field.  Its word and its class are then the same expressions.
-- The winner is carried over by induction on the number of rounds.
-- Contributed by Claude (Anthropic), 18 December 2026.

namespace Lax366914Proofs.GeographyPremise

open Lax366914

/-- The same digraph, read as an input of this submission. -/
def carry (G : Lax512824.Geography.Input) : Geography.Input :=
  ⟨G.n, G.arc, G.start⟩

theorem word_carry (G : Lax512824.Geography.Input) :
    Geography.word (carry G) = Lax512824.Geography.word G :=
  rfl

theorem class_carry (G : Lax512824.Geography.Input) :
    Geography.OriginalClass (carry G) ↔ Lax512824.Geography.OriginalClass G :=
  Iff.rfl

theorem winningAfter_carry (G : Lax512824.Geography.Input) :
    ∀ (rounds : ℕ) (v : Fin G.n) (seen : Finset (Fin G.n)),
      Geography.WinningAfter (carry G) rounds v seen ↔
        Lax512824.Geography.WinningAfter G rounds v seen
  | 0, _, _ => Iff.rfl
  | rounds + 1, v, seen => by
      constructor
      · rintro ⟨e, he, hn⟩
        exact ⟨e, he, fun h => hn ((winningAfter_carry G rounds e.2 (insert e.2 seen)).mpr h)⟩
      · rintro ⟨e, he, hn⟩
        exact ⟨e, he, fun h => hn ((winningAfter_carry G rounds e.2 (insert e.2 seen)).mp h)⟩

theorem winning_carry (G : Lax512824.Geography.Input) :
    Geography.Winning (carry G) ↔ Lax512824.Geography.Winning G :=
  winningAfter_carry G G.n G.start {G.start}

/-- The transfer, with the statement of lax-512824 as a hypothesis. -/
theorem transfer
    (h : Lax512824.Hardness.HardOn Lax512824.Geography.OriginalClass
      (fun G => ¬ Lax512824.Geography.Winning G)) :
    LichtensteinSipser.HardOn Geography.OriginalClass (fun G => ¬ Geography.Winning G) := by
  intro A hA
  obtain ⟨f, hf, hw⟩ := h A hA
  refine ⟨f, hf, fun w => ?_⟩
  obtain ⟨G, hword, hclass, hyes⟩ := hw w
  exact ⟨carry G, (word_carry G).trans hword, (class_carry G).mpr hclass,
    hyes.trans (not_congr (winning_carry G)).symm⟩

/--
---
conclusion: Lax366914.LichtensteinSipser.hard
assumptions:
  - Lax512824.Hardness.hard
---
The Geography hardness statement of this submission is the hardness theorem of
lax-512824.  That submission states the theorem for its own copy of the same
definitions, and the statement is carried over one digraph at a time.
-/
theorem hard :
    LichtensteinSipser.HardOn Geography.OriginalClass (fun G => ¬ Geography.Winning G) :=
  transfer Lax512824.Hardness.hard

end Lax366914Proofs.GeographyPremise
