import PAK.Corridor
import PAK.CorridorDefs
import Mathlib.Data.Fintype.Sum

/-! One step of the simultaneous corridor expansion. -/
namespace PAK.Geometry.CorridorStep
open Lax68.Planar Lax68.StraightLineDrawings

variable {X : Type*}

def part (H : SimpleGraph X) (P : X → Prop) : SimpleGraph {v // P v} where
  Adj x y := H.Adj x.val y.val
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun _ e => H.loopless.irrefl _ e⟩

private theorem corner_inj {a b x y : X} (ab : a ≠ b) (ax : a ≠ x) (ay : a ≠ y)
    (bx : b ≠ x) (by' : b ≠ y) (xy : x ≠ y) :
    Function.Injective ![a,b,x,y] := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (ab h).elim | exact (ax h).elim | exact (ay h).elim |
      exact (bx h).elim | exact (by' h).elim | exact (xy h).elim |
      exact (ab h.symm).elim | exact (ax h.symm).elim | exact (ay h.symm).elim |
      exact (bx h.symm).elim | exact (by' h.symm).elim | exact (xy h.symm).elim

/-- The new end near a meets a, and possibly the other end or b.
The new end near b satisfies the symmetric condition. -/
theorem grow_pair [Finite X] {H : SimpleGraph X} {P Q : X → Prop} {a b x y : X}
    (mode : Bool) (prev : IsPlanar (part H P))
    (base : H.Adj a b) (pa : P a) (pb : P b) (nx : ¬ P x) (ny : ¬ P y) (xy : x ≠ y)
    (change : ∀ t, Q t ↔ P t ∨ t = x ∨ t = y)
    (nearX : ∀ z, H.Adj x z → z = a ∨ (mode = false ∧ z = b) ∨ (mode = true ∧ z = y))
    (nearY : ∀ z, H.Adj y z → z = b ∨ (mode = false ∧ z = a) ∨ (mode = true ∧ z = x)) :
    IsPlanar (part H Q) := by
  let f := fun v : {t // P t} => (⟨v.val,(change _).mpr (.inl v.property)⟩ : {t // Q t})
  let a' := f ⟨a,pa⟩
  let b' := f ⟨b,pb⟩
  let x' : {t // Q t} := ⟨x,(change _).mpr (.inr (.inl rfl))⟩
  let y' : {t // Q t} := ⟨y,(change _).mpr (.inr (.inr rfl))⟩
  let g : Fin 4 → {t // Q t} := ![a',b',x',y']
  have fi : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun y : {t // Q t} => y.val) e)
  have gi : Function.Injective g := by
    have ends (i : {t // P t}) : f i ≠ x' ∧ f i ≠ y' := by
      have h : P (f i).val := i.property
      exact ⟨fun e => nx (show P x'.val by rw [← e]; exact h),
        fun e => ny (show P y'.val by rw [← e]; exact h)⟩
    exact corner_inj (fun t => base.ne (congrArg Subtype.val t)) (ends _).1 (ends _).2
      (ends _).1 (ends _).2 (fun t => xy (congrArg Subtype.val t))
  have cap (u) (v) (e : f u = g v) : v = 0 ∨ v = 1 := by
    have hh : P (g v).val := by rw [← e]; exact u.property
    fin_cases v
    · exact .inl rfl
    · exact .inr rfl
    · exact (nx hh).elim
    · exact (ny hh).elim
  have cover (z : {t // Q t}) : (∃ i, f i = z) ∨ (∃ j, g j = z) := by
    rcases (change _).mp z.property with old|eq|eq
    · exact .inl ⟨⟨_,old⟩,rfl⟩
    · exact .inr ⟨2,Subtype.ext eq.symm⟩
    · exact .inr ⟨3,Subtype.ext eq.symm⟩
  let localEdge := fun w z => ∃ i j, (Corridor mode).Adj i j ∧ g i = w ∧ g j = z
  have hit (w z : {t // Q t}) (e : H.Adj w.val z.val) (hw : ¬ P w.val) : localEdge w z := by
    rcases ((change _).mp w.property).resolve_left hw with ex|ey
    · rw [ex] at e
      rcases nearX _ e with eq | ⟨m,eq⟩ | ⟨m,eq⟩
      · exact ⟨2,0,⟨by decide,.inr (.left mode)⟩,Subtype.ext ex.symm,Subtype.ext eq.symm⟩
      · exact ⟨2,1,⟨by decide,.inr (m.symm ▸ Link.altR)⟩,Subtype.ext ex.symm,Subtype.ext eq.symm⟩
      · exact ⟨2,3,⟨by decide,.inl (m.symm ▸ Link.top)⟩,Subtype.ext ex.symm,Subtype.ext eq.symm⟩
    · rw [ey] at e
      rcases nearY _ e with eq | ⟨m,eq⟩ | ⟨m,eq⟩
      · exact ⟨3,1,⟨by decide,.inr (.right mode)⟩,Subtype.ext ey.symm,Subtype.ext eq.symm⟩
      · exact ⟨3,0,⟨by decide,.inr (m.symm ▸ Link.altL)⟩,Subtype.ext ey.symm,Subtype.ext eq.symm⟩
      · exact ⟨3,2,⟨by decide,.inr (m.symm ▸ Link.top)⟩,Subtype.ext ey.symm,Subtype.ext eq.symm⟩
  obtain ⟨D⟩ := prev
  obtain ⟨E,hl,hr,bounds⟩ := corridor mode
  have anchor : (part H P).Adj ⟨a,pa⟩ ⟨b,pb⟩ := base
  suffices h : ∃ p : StraightLineDrawing (part H Q), ∀ i, p.point (f i) = D.point i from
    ⟨h.choose⟩
  apply insert_drawing D E anchor hl hr bounds f g fi gi rfl rfl cap cover
  intro w z e
  by_cases hw : P w.val
  · by_cases hz : P z.val
    · exact .inl ⟨⟨_,hw⟩,⟨_,hz⟩,e,rfl,rfl⟩
    obtain ⟨i,j,d,a',b'⟩ := hit z w e.symm hz
    exact .inr ⟨j,i,d.symm,b',a'⟩
  · exact .inr (hit w z e hw)

end PAK.Geometry.CorridorStep
