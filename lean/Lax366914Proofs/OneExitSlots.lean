import Lax366914Proofs.NKPolyEnum
import Lax366914Proofs.NKPolyLabels

/-! Enumerating the output labels of Proposition 2.
Three options provide the new start and the fork vertices. The other
slots run through the source vertices and ordered pairs. -/

namespace Lax366914Proofs.OneExit
open Lax366914.Geography Lax434930.PolynomialTime
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming NKPoly

private abbrev Raw (A : Type*) := Option (Option (Option (A ⊕ (A × A))))

private def slots : Domain.{1} := (points.sum (points.prod points)).opt.opt.opt

private def toLabel (G : Input) : Raw (Fin G.n) → Label G
  | none => .start
  | some none => .x
  | some (some none) => .y
  | some (some (some (.inl v))) => .old v
  | some (some (some (.inr (u,v)))) => .leaf u v

private def toRaw (G : Input) : Label G → Raw (Fin G.n)
  | .start => none
  | .x => some none
  | .y => some (some none)
  | .old v => some (some (some (.inl v)))
  | .leaf u v => some (some (some (.inr (u,v))))

private theorem toRaw_left (G : Input) : Function.LeftInverse (toRaw G) (toLabel G) := by
  rintro (_|(_|(_|(v|⟨u,v⟩)))) <;> rfl

private theorem toRaw_right (G : Input) : Function.RightInverse (toRaw G) (toLabel G) := by
  intro u
  cases u <;> rfl

private def asCode {I : Type} : Raw (Number I) → LabelCode I
  | none => ⟨0, .constant 0, .constant 0⟩
  | some none => ⟨1, .constant 0, .constant 0⟩
  | some (some none) => ⟨2, .constant 0, .constant 0⟩
  | some (some (some (.inl v))) => ⟨3, v, .constant 0⟩
  | some (some (some (.inr (u,v)))) => ⟨4, u, v⟩

private theorem asCode_ok {I : Type} (a : I → Word) (G : Input) (s : Raw (Number I))
    (v : Raw (Fin G.n)) (hs : slots.ok a G s v) : Represents a G (asCode s) (toLabel G v) := by
  rcases s with (_|(_|(_|(x|⟨x,y⟩)))) <;> rcases v with (_|(_|(_|(u|⟨u,v⟩))))
  all_goals first | exact False.elim hs | rfl | exact ⟨rfl,hs⟩

def labels (G : Input) : List (Label G) := (slots.vals G).map (toLabel G)

theorem labels_nodup (G : Input) : (labels G).Nodup :=
  (slots.nodup G).map (toRaw_left G).injective

theorem labels_mem (G : Input) (u : Label G) : u ∈ labels G :=
  List.mem_map.mpr ⟨toRaw G u, slots.mem G _, toRaw_right G u⟩

def labelLoop {I : Type} (n : Number I)
    (body : ∀ {J : Type}, (I → J) → LabelCode J → Code J) : Code I :=
  slots.loop n (fun r s => body r (asCode s))

theorem labelLoop_run {I : Type} (n : Number I)
    (body : ∀ {J : Type}, (I → J) → LabelCode J → Code J)
    (a : I → Word) (G : Input) (f : Label G → Word) (hn : n.value a = G.n)
    (hb : ∀ {J : Type} (r : I → J) (b : J → Word), (∀ i, b (r i) = a i) →
      ∀ s v, Represents b G s v → (body r s).eval b = f v) :
    (labelLoop n body).eval a = (labels G).flatMap f := by
  unfold labels
  erw [List.flatMap_map]
  unfold labelLoop
  refine slots.run n _ a G (f ∘ toLabel G) hn ?_
  intro J r b hr s v hs
  exact hb r b hr (asCode s) (toLabel G v) (asCode_ok b G s v hs)

end Lax366914Proofs.OneExit
