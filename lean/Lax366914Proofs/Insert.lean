import Lax366914Proofs.SplitStep
import Lax366914Proofs.Extend
import Lax366914Proofs.Stack
import Lax366914Proofs.Subdivide

/-! Straight-line insertions on a finite label type. Only desired edges are
required in the new graph. This permits discarding temporary edges. -/

namespace Lax366914Proofs.Geo
open Lax68.Planar Lax68.StraightLineDrawings

variable {V : Type*} [Finite V] {G H : SimpleGraph V} {x y P Q : V}

theorem wedge (hG : IsPlanar G) (hP : G.Adj x P) (hQ : G.Adj x Q) (hpq : P ≠ Q)
    (hxy : x ≠ y) (hPy : P ≠ y) (hQy : Q ≠ y)
    (hthree : ∀ a b, G.Adj x a → G.Adj x b → a ≠ P → a ≠ Q → b ≠ P → b ≠ Q → a = b)
    (hold : ∀ {a b}, H.Adj a b → a ≠ y → b ≠ y → G.Adj a b)
    (hy : ∀ {b}, H.Adj y b → b = x ∨ b = P ∨ b = Q) : IsPlanar H := by
  classical
  obtain ⟨D⟩ := hG
  obtain ⟨w,hw⟩ := wedge_direction D hP hQ hpq H
    (fun a => if a = y then D.point x else D.point a) y (fun a ha => if_neg ha)
    hxy hPy hQy (by simp [hxy]) (fun _ ha hn => hold ha hxy hn) hthree
    (fun _ ha hn => (hy ha).resolve_left hn)
  refine insert_planar D hxy hold ?_ hw
  intro a ha hn
  rcases (hy ha).resolve_left hn with rfl | rfl
  · exact hP
  · exact hQ

theorem stack (hG : IsPlanar G) (hP : G.Adj x P) (hxy : x ≠ y) (hPy : P ≠ y)
    (hold : ∀ {a b}, H.Adj a b → a ≠ y → b ≠ y → G.Adj a b)
    (hy : ∀ {b}, H.Adj y b → b = x ∨ b = P) : IsPlanar H := by
  classical
  obtain ⟨D⟩ := hG
  obtain ⟨w,hw⟩ := stack_direction (H := H) D hP hxy hPy
    (fun _ ha hn => hold ha hxy hn) (fun _ ha hn => (hy ha).resolve_left hn)
  exact insert_planar D hxy hold (fun ha hn => ((hy ha).resolve_left hn).symm ▸ hP) hw

theorem subdivide (hG : IsPlanar G) (hP : G.Adj x P) (hxy : x ≠ y) (hPy : P ≠ y)
    (hold : ∀ {a b}, H.Adj a b → a ≠ y → b ≠ y → G.Adj a b)
    (hy : ∀ {b}, H.Adj y b → b = x ∨ b = P)
    (hno : ¬ H.Adj x P) : IsPlanar H := by
  classical
  obtain ⟨D⟩ := hG
  have hw := subdivide_direction D hP hxy hPy
    (fun _ ha hn => hold ha hxy hn) (fun _ ha hn => (hy ha).resolve_left hn) hno
  exact insert_planar D hxy hold (fun ha hn => ((hy ha).resolve_left hn).symm ▸ hP) hw

theorem pendant (hG : IsPlanar G) (hxy : x ≠ y)
    (hold : ∀ {a b}, H.Adj a b → a ≠ y → b ≠ y → G.Adj a b)
    (hy : ∀ {b}, H.Adj y b → b = x) : IsPlanar H := by
  classical
  obtain ⟨D⟩ := hG
  obtain ⟨w,hw⟩ := pendant_direction (H := H) D hxy
    (fun _ ha hn => hold ha hxy hn) (fun _ ha hn => hn (hy ha))
  exact insert_planar D hxy hold (fun ha hn => (hn (hy ha)).elim) hw

end Lax366914Proofs.Geo
