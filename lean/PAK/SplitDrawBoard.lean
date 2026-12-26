import PAK.Winner
import PAK.Attached
import PAK.SplitDrawConnected

/-!
# Connectivity of the actual Arc Kayles board

One intact shared copy links the two posts at each non-start site.
Source edges can therefore be followed in either direction between exit
posts. The regularity result that every survivor is attached to a post
then covers every live vertex, including the copies at the start.
-/

namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open scoped Classical

variable (D : Geography.Input) (c : Fin D.n → Bool)
local notation "S" => live D c
local notation "G" => graph D c

private theorem exit_live (i : Fin D.n) : B i ∈ S :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩

private theorem cross_shared (P : Vertex D.n → Prop)
    (same : ∀ x y, x ∈ S → y ∈ S → (G).Adj x y → (P x ↔ P y))
    (i : Fin D.n) (ha : A i ∈ S) : P (A i) ↔ P (B i) := by
  let k : Fin 38 := 24
  let r := copy (lab c i) k
  have hh := label_cases c i
  have hq := valid_index hh k
  have present' (z : Fin 43) (hz : z.val < r.n) : limb i k z ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, .intro (.inr (by decide)) hz⟩
  have via_root (v : ℕ) (hv : v < r.n) :
      ∀ z : Fin 43, z.val = v → (P (limb i k 0) ↔ P (limb i k z)) := by
    have p := root_reachable hh hq hv
    clear hv
    induction p with
    | refl =>
      intro z hz
      rw [show z = 0 from Fin.ext hz]
    | @tail u v _ link ih =>
      intro z hz
      subst v
      obtain ⟨lt,hi,_⟩ := edge_spec hh hq link
      let w : Fin 43 := ⟨u,lt.trans z.isLt⟩
      refine (ih w rfl).trans (same _ _ (present' w (lt.trans hi)) (present' z hi)
        ⟨?_, .inl (.tree i k w z link)⟩)
      intro eq
      exact lt.ne (congrArg Fin.val (show w = z by simpa [limb] using eq))
  have marks (h : ℕ) (hh' : h = 4 ∨ h = 8) :
      ∃ y : Fin 43, some y.val ∈ (copy h 24).ys := by
    rcases hh' with rfl | rfl <;> decide +kernel
  obtain ⟨y,hy⟩ := marks _ hh
  have hx : r.x < r.n := (mark_spec hh hq (.inl rfl)).1
  let x : Fin 43 := ⟨r.x, hx.trans_le (row_spec hh hq).1⟩
  have hy' : y.val < r.n := (mark_spec hh hq (.inr hy)).1
  exact (same _ _ ha (present' x hx)
      ⟨by simp [A,limb],.inl (.entrance i k x (by decide) rfl)⟩).trans
    (((via_root _ hx x rfl).symm.trans (via_root _ hy' y rfl)).trans
    (same _ _ (exit_live D c i) (present' y hy')
      ⟨by simp [B,limb],.inl (.exit i k y (.inl ⟨by decide,by decide,hy⟩))⟩).symm)

/-- The construction preserves connectivity when the start has no incoming arcs. -/
theorem board_connected (hc : Geography.Bipartition D c)
    (conn : (Geography.underlying D).Connected) (zero : Geography.indegree D D.start = 0) :
    (boardGraph D c).Connected := by
  let start : ↥(live D c) := ⟨B D.start,exit_live D c D.start⟩
  let P (x : Vertex D.n) := ∀ hx : x ∈ S, (boardGraph D c).Reachable start ⟨x,hx⟩
  have same (x y) (hx : x ∈ S) (hy : y ∈ S) (a : (G).Adj x y) : P x ↔ P y := by
    have edge : (boardGraph D c).Adj ⟨x,hx⟩ ⟨y,hy⟩ := a
    exact ⟨fun t _ => (t hx).trans edge.reachable, fun t _ => (t hy).trans edge.symm.reachable⟩
  have pair := cross_shared D c P same
  have route (i j) (a : D.arc i j) : P (B i) ↔ P (B j) := by
    have ha : A j ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change j ≠ D.start
      rintro rfl
      have pos : 0 < Geography.indegree D D.start :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩
      exact pos.ne' zero
    exact (same _ _ (exit_live D c i) ha ((layout D c hc).route i j a)).trans (pair j ha)
  have exits' (i : Fin D.n) : P (B i) := by
    have path := ((Geography.underlying D).reachable_iff_reflTransGen _ _).mp (conn D.start i)
    induction path with
    | refl => exact fun _ => .rfl
    | tail _ adj ih =>
      rcases adj.2 with a|a
      · exact (route _ _ a).mp ih
      · exact (route _ _ a).mpr ih
  have all (v : Vertex D.n) (h : Attached (layout D c hc) (live D c) v) : P v := by
    induction h with
    | a i ha => exact (pair i ha).mpr (exits' i)
    | b i _ => exact exits' i
    | step h e hv ih => exact (same _ _ h.mem hv e).mp ih
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨start, fun v => all v.val (mem_attached.mp ?_) v.property⟩
  rw [regular_attached (initial D c hc)]
  exact v.property

end PAK.Core
