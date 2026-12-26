import PAK.Rules

/-! The lower-target half of the mex argument, for a board obeying
the local rules. Only an actual move of the unrestricted graph is a witness. -/
namespace PAK.Board
open Lax366914 Lax366914Proofs
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical
variable {D : Geography.Input} {V : Type} [DecidableEq V]
  {L : Board D V} {R : Finset V → Prop} {S T : Finset V}

theorem bounded (r : L.Rules R) (hs : R S) : L.F S < 16 := by
  have h : L.g S ≤ 2 := Posts.bound D (r.unique hs) r.degree
  exact Nat.xor_lt_two_pow (n := 4)
    (Nat.xor_lt_two_pow (n := 4) (by omega) (r.small hs)) (Offsets.high_lt (L.high S))

private theorem large (r : L.Rules R) (hs : R S) {t : ℕ} (ht : t < L.F S)
    (hd : 4 ≤ L.F S ^^^ t) :
    ∃ e ∈ moves L.graph S, L.After R (remove S e.1 e.2) ∧ L.F (remove S e.1 e.2) = t := by
  have need : ¬ L.A S ⊆ L.B S := by
    intro h
    have small : L.F S ≤ 2 := by
      rw [F, r.balanced hs h, L.charge_zero h, Nat.xor_zero, Nat.xor_zero]
      exact Posts.bound D (r.unique hs) r.degree
    exact hd.not_gt (Nat.xor_lt_two_pow (n := 2) (by omega) (by omega))
  obtain ⟨i, ha, hb⟩ := Finset.not_subset.mp need
  have hf := bounded r hs
  obtain ⟨hq, hblock⟩ := Offsets.index (L.labels i) hd
    (Nat.xor_lt_two_pow (n := 4) hf (ht.trans hf))
  obtain ⟨x, hx, adj, off⟩ := r.supply hs ha hb _ hq hblock
  obtain ⟨hm, ho⟩ := L.mem_P.mp hx
  refine ⟨(L.a i, x), (mem_moves _).mpr ⟨L.mem_A.mp ha, hm, adj⟩,
    (r.entry hs ha hb hx adj).1, ?_⟩
  change L.F (remove S (L.a i) x) = t
  obtain ⟨hg, hh⟩ := L.lone ha hb ho
  have h := L.delta S (remove S (L.a i) x)
  have hp : L.forest (remove S (L.a i) x) = value L.graph ((L.P S).erase x) := by
    rw [forest, (L.entrance S i ho).2.2]
  rw [hg, hh, hp, off, Nat.xor_self, Nat.xor_zero, Nat.xor_xor_cancel_left,
      Nat.xor_comm (L.label i), Nat.xor_xor_cancel_right] at h
  simpa only [Nat.xor_xor_cancel_left] using congrArg (fun z => L.F S ^^^ z) h

private theorem small (r : L.Rules R) (hs : R S) {t : ℕ} (ht : t < L.F S)
    (hd : L.F S ^^^ t < 4) :
    ∃ e ∈ moves L.graph S, L.After R (remove S e.1 e.2) ∧ L.F (remove S e.1 e.2) = t := by
  have hk := Offsets.low_lt (L.high S) (bounded r hs) ht hd
  rw [F, Nat.xor_xor_cancel_right] at hk
  rcases Nat.lt_xor_cases hk with hl | hr
  · obtain ⟨e, he, heq⟩ := Posts.reachable D hl
    obtain ⟨hm, hh⟩ := L.token he
    obtain ⟨ha, hb, hp⟩ := L.external S e.1 e.2
    refine ⟨(L.b e.1, L.a e.2), hm, r.follow hs he, ?_⟩
    change L.F (remove S (L.b e.1) (L.a e.2)) = t
    rw [F, hh, g, ha, hb, heq]
    have same : L.forest (remove S (L.b e.1) (L.a e.2)) = L.forest S :=
      congrArg (value L.graph) hp
    rw [same, Nat.xor_xor_cancel_right, Nat.xor_xor_cancel_right]
  · obtain ⟨e, he, heq⟩ := reaches L.graph hr
    obtain ⟨u, v, ha⟩ := (mem_moves _).mp he
    obtain ⟨a, b, p⟩ := L.internal S (L.mem_P.mp u).2 (L.mem_P.mp v).2
    have hg : L.g (remove S e.1 e.2) = L.g S := by rw [g, a, b]; rfl
    have hh : L.H (remove S e.1 e.2) = L.H S := by rw [H, a, b]; rfl
    have hp : L.forest (remove S e.1 e.2) = value L.graph (remove (L.P S) e.1 e.2) :=
      congrArg (value L.graph) p
    have hit : L.F (remove S e.1 e.2) = t := by
      rw [F, hg, hh, hp, heq, Nat.xor_comm (L.g S), Nat.xor_xor_cancel_right,
        Nat.xor_xor_cancel_right]
    refine ⟨e, (mem_moves _).mpr ⟨L.sub u, L.sub v, ha⟩, r.low hs he ?_, hit⟩
    rw [← hit, L.delta, hg, hh, hp, Nat.xor_self, Nat.xor_self, Nat.xor_zero,
      Nat.xor_zero] at hd
    exact hd

theorem lower (r : L.Rules R) (hs : R S) {t : ℕ} (ht : t < L.F S) :
    ∃ e ∈ moves L.graph S, L.After R (remove S e.1 e.2) ∧ L.F (remove S e.1 e.2) = t := by
  rcases lt_or_ge (L.F S ^^^ t) 4 with h | h
  · exact small r hs ht h
  · exact large r hs ht h

end PAK.Board
