import PAK.SinkDefs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! The old graph is unchanged, with a two-edge path attached at v. -/
namespace PAK.Sink
open Lax366914.Geography PAK.Subdivision

variable (D : Input) (v : Fin D.n)
local notation "G" => underlying (extend D v)

private theorem lift_edge {x y : Fin D.n} (h : (underlying D).Adj x y) :
    (G).Adj (old x) (old y) := by
  refine ⟨fun eq => h.ne (by simpa [old] using eq),?_⟩
  rcases h.2 with h|h
  · exact .inl (.inl ⟨x,y,h,rfl,rfl⟩)
  · exact .inr (.inl ⟨y,x,h,rfl,rfl⟩)

theorem connected (conn : (underlying D).Connected) : (G).Connected := by
  have lifted (i : Fin D.n) : (G).Reachable (old v) (old i) := by
    have h := ((underlying D).reachable_iff_reflTransGen v i).mp (conn v i)
    induction h with
    | refl => exact .rfl
    | tail _ adj ih => exact ih.trans (lift_edge D v adj).reachable
  have va : (G).Adj (old v) (a D.n) :=
    ⟨fun e => Fin.succ_ne_zero v (Fin.succ_inj.mp e),.inl (.inr (.inl ⟨rfl,rfl⟩))⟩
  have ab : (G).Adj (a D.n) (b D.n) :=
    ⟨by simp [a,b],.inl (.inr (.inr (.inl ⟨rfl,rfl⟩)))⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨old v,fun i => ?_⟩
  refine Fin.cases (va.reachable.trans ab.reachable) (fun j => ?_) i
  exact Fin.cases va.reachable lifted j

end PAK.Sink
