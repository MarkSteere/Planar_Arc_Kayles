import PAK.SinkDefs
import PAK.AssembleBase
import PAK.CorridorExpand

/-! Put a and b on the two tips of any expanded edge incident to v.
For a one-vertex source, a single four-point template suffices. -/
namespace PAK.Sink
open Lax366914.Geography PAK.Subdivision PAK.Geometry Lax68.Planar

variable (D : Input) (v : Fin D.n)

private theorem embed {V : Type} {G : SimpleGraph V} (hp : IsPlanar G)
    (f : Fin D.n → V) (fi : Function.Injective f)
    (edge : ∀ u w, (underlying D).Adj u w → G.Adj (f u) (f w))
    (x y : V) (fx : ∀ i, f i ≠ x) (fy : ∀ i, f i ≠ y)
    (vx : G.Adj (f v) x) (xy : G.Adj x y) :
    IsPlanar (underlying (extend D v)) := by
  let g : Fin (D.n+2) → V := Fin.cases y (Fin.cases x f)
  have ea : g (a D.n) = x := rfl
  have eb : g (b D.n) = y := rfl
  have eo (i) : g (old i) = f i := rfl
  have tr (j : Fin (D.n+2)) : j = b D.n ∨ j = a D.n ∨ ∃ i, j = old i := by
    refine Fin.cases (.inl rfl) (fun k => .inr ?_) j
    exact Fin.cases (.inl rfl) (fun i => .inr ⟨i,rfl⟩) k
  have gi : Function.Injective g := by
    intro i j eq
    rcases tr i with rfl|rfl|⟨s,rfl⟩ <;> rcases tr j with rfl|rfl|⟨t,rfl⟩ <;>
      simp only [ea,eb,eo] at eq
    · rfl
    · exact (xy.ne eq.symm).elim
    · exact (fy t eq.symm).elim
    · exact (xy.ne eq).elim
    · rfl
    · exact (fx t eq.symm).elim
    · exact (fy s eq).elim
    · exact (fx s eq).elim
    · exact congrArg old (fi eq)
  have forward (i j) (ne : i ≠ j) (e : (extend D v).arc i j) : G.Adj (g i) (g j) := by
    rcases e with ⟨u,w,h,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact edge u w ⟨fun eq => ne (congrArg old eq),.inl h⟩
    · exact vx
    · exact xy
    · exact xy.symm
  apply planar_of_inclusion hp g gi
  rintro i j ⟨ne,e|e⟩
  · exact forward _ _ ne e
  · exact (forward _ _ ne.symm e).symm

theorem planar (hp : IsPlanar (underlying D)) (conn : (underlying D).Connected) :
    IsPlanar (underlying (extend D v)) := by
  by_cases h : ∃ w, (underlying D).Adj v w
  · obtain ⟨w,e⟩ := h
    have large := expand_planar _ (fun _ _ => true) (fun _ _ => rfl) hp
    apply embed D v large Sum.inl Sum.inl_injective _ (tip e) (tip e.symm)
    · exact fun _ => by simp [tip]
    · exact fun _ => by simp [tip]
    · exact ⟨by simp [tip],.inl (.own e)⟩
    · exact ⟨fun eq => e.ne (tip_eq.mp eq).1,.inl (.across e rfl)⟩
    · exact fun _ _ a => ⟨fun eq => a.ne (Sum.inl.inj eq),.inl (.base a)⟩
  · have alone (i : Fin D.n) : v = i := by
      by_contra ne
      exact h ((conn v i).nonempty_neighborSet_left ne)
    obtain ⟨g,_⟩ := corridor true
    refine embed D v (G := Corridor true) ⟨g⟩ (fun _ => 0)
      (fun i j _ => (alone i).symm.trans (alone j)) ?_ 2 3
      (fun _ => by decide) (fun _ => by decide)
      ⟨by decide,.inl (.left _)⟩ ⟨by decide,.inl .top⟩
    exact fun i j a => (a.ne ((alone i).symm.trans (alone j))).elim

end PAK.Sink
