import PAK.PassageDefs
import PAK.Distances

/-! Transfer the two separation bounds from a row to a pair of distinct
spokes in one physical tree copy. -/
namespace PAK.Passage
open Lax366914 PAK.Construction PAK.Core PAK.Data

private theorem reverse {r : Row} {u v n : ℕ} (p : Distances.Walk r u v n) :
    Distances.Walk r v u n := by
  suffices aux : ∀ z m, Distances.Walk r u z m → Distances.Walk r v z (n + m) by
    exact aux _ 0 (.nil u)
  induction p with
  | nil => intro _ _ w; simpa using w
  | step edge _ ih =>
    intro z m w
    rw [Nat.add_right_comm]
    exact ih _ (m+1) (.step edge.symm w)

private theorem exit_index {h : ℕ} (hh : h = 4 ∨ h = 8) {k : Fin 38}
    (lo : 24 ≤ k.val) (up : k.val < 32) {v : ℕ} (hy : some v ∈ (copy h k).ys) :
    ∃ j : Fin 4, (copy h k).ys[j.val]? = some (some v) := by
  have sm : index h k < 4 := by rw [index, if_neg (by omega), if_pos up]; omega
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hy
  have len : (copy h k).ys.length = 4 :=
    (row_spec hh (valid_index hh k)).2.2.2.2.1.trans (if_pos sm)
  refine ⟨⟨j,hj.trans_eq len⟩,?_⟩
  change (copy h k).ys[j]? = _
  rw [List.getElem?_eq_getElem hj, eq]

private theorem through {h : ℕ} (hh : h = 4 ∨ h = 8) {k : Fin 38}
    {v w : Fin 43} {n : ℕ} (up : k.val < 32) (hv : v.val = (copy h k).x)
    (hw : ExitMark h k w) (p : Distances.Walk (copy h k) v.val w.val n) : 4 ≤ n := by
  rcases hw with ⟨lo,_,hy⟩ | ⟨hk,_⟩
  · have sm : index h k < 4 := by rw [index, if_neg (by omega), if_pos up]; omega
    obtain ⟨j,hj⟩ := exit_index hh lo up hy
    rw [hv] at p
    exact Distances.entrance_exit hh (q := ⟨_, sm⟩) (j := j) hj p
  · omega

private theorem returning {h : ℕ} (hh : h = 4 ∨ h = 8) {k : Fin 38}
    {v w : Fin 43} {n : ℕ} (hv : ExitMark h k v) (hw : ExitMark h k w)
    (ne : v ≠ w) (p : Distances.Walk (copy h k) v.val w.val n) : 8 ≤ n := by
  rcases hv with ⟨lo,up,hv⟩ | ⟨hk,eqv⟩ <;> rcases hw with ⟨_,up',hw⟩ | ⟨hk',eqw⟩
  · have sm : index h k < 4 := by rw [index, if_neg (by omega), if_pos up]; omega
    obtain ⟨i,hi⟩ := exit_index hh lo up hv
    obtain ⟨j,hj⟩ := exit_index hh lo up hw
    have ij : i ≠ j := by
      rintro rfl
      exact ne (Fin.ext (Option.some.inj (Option.some.inj (hi.symm.trans hj))))
    exact Distances.exit_exit hh (q := ⟨_, sm⟩) ij hi hj p
  · omega
  · omega
  · exact (ne (Fin.ext (eqv.trans eqw.symm))).elim

variable {D : Geography.Input} {c : Fin D.n → Bool} {x y : Vertex D.n}
  {i : Fin D.n} {k : Fin 38} {v w : Fin 43}

private theorem spoke (hx : IsPost x) (e : (graph D c).Adj x (limb i k v)) :
    (x = A i ∧ k.val < 32 ∧ v.val = (copy (lab c i) k).x) ∨
    (x = B i ∧ ExitMark (lab c i) k v) := by
  rcases hx with ⟨j,rfl⟩|⟨j,rfl⟩ <;> rcases e.2 with e|e
  · cases e with
    | entrance _ _ _ hk mark => exact .inl ⟨rfl,hk,mark⟩
  · cases e
  · cases e with
    | exit _ _ _ mark => exact .inr ⟨rfl,mark⟩
  · cases e

theorem spoke_bounds (hx : IsPost x) (hy : IsPost y)
    (e : (graph D c).Adj x (limb i k v)) (f : (graph D c).Adj y (limb i k w))
    (ne : x = y → v ≠ w) {n : ℕ} (p : Distances.Walk (copy (lab c i) k) v.val w.val n) :
    8 ≤ n ∨ (phase c x ≠ phase c y ∧ 4 ≤ n) := by
  have hh := label_cases c i
  rcases spoke hx e with ⟨rfl,hk,hv⟩|⟨rfl,hv⟩ <;>
    rcases spoke hy f with ⟨rfl,hk',hw⟩|⟨rfl,hw⟩
  · exact (ne rfl (Fin.ext (hv.trans hw.symm))).elim
  · exact .inr ⟨by simp [phase,A,B],through hh hk hv hw p⟩
  · exact .inr ⟨by simp [phase,A,B],through hh hk' hw hv (reverse p)⟩
  · exact .inl (returning hh hv hw (ne rfl) p)

end PAK.Passage
