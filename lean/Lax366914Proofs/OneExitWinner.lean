import Lax366914Proofs.OneExitNames

/-! The extra start gives one forced move. A fork replaces one choice
by a two-move detour, and each copy of a split sink is terminal. -/
namespace Lax366914Proofs.OneExit

open Lax366914.Geography
open scoped Classical

variable {G H : Input}

private theorem unroll (D : Input) (k : ℕ) (u : Fin D.n) (S : Finset (Fin D.n)) :
    WinningAfter D (k+1) u S ↔
    ∃ v, D.arc u v ∧ v ∉ S ∧ ¬ WinningAfter D k v (insert v S) := by
  rw [WinningAfter]
  constructor
  · rintro ⟨e, he, hn⟩
    obtain ⟨ht, ha, hf⟩ := (Finset.mem_filter.mp he).2
    exact ⟨e.2, ht ▸ ha, hf, hn⟩
  · rintro ⟨v, ha, hf, hn⟩
    exact ⟨(u,v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ha, hf⟩, hn⟩

private theorem capacity (D : Input) (S : Finset (Fin D.n)) :
    S.card ≤ D.n := by simpa using Finset.card_le_univ S

private theorem stable (D : Input) (k : ℕ) (u : Fin D.n) (S : Finset (Fin D.n))
    (hk : D.n ≤ S.card + k) :
    WinningAfter D (k+1) u S ↔ WinningAfter D k u S := by
  induction k generalizing u S with
  | zero =>
    rw [unroll, WinningAfter]
    refine iff_false_intro ?_
    rintro ⟨v, _, hv, _⟩
    have h := capacity D (insert v S)
    rw [Finset.card_insert_of_notMem hv] at h
    omega
  | succ k ih =>
    rw [unroll, unroll D k]
    apply exists_congr
    intro v
    refine and_congr_right (fun _ => and_congr_right (fun hv => not_congr ?_))
    apply ih
    rw [Finset.card_insert_of_notMem hv]
    omega

private def winAt (D : Input) := WinningAfter D D.n

private theorem turn (D : Input) (u : Fin D.n) (S : Finset (Fin D.n)) :
    winAt D u S ↔ ∃ v, D.arc u v ∧ v ∉ S ∧ ¬ winAt D v (insert v S) :=
  (stable D D.n u S (by omega)).symm.trans (unroll D D.n u S)

private theorem turnLabel (hG : OriginalClass G) (C : Coding G H)
    {i : Fin H.n} {a : Label G} (ha : C.name i = a) (T : Finset (Fin H.n)) :
    winAt H i T ↔ ∃ b, edge G a b ∧ C.idOf b ∉ T ∧
      ¬ winAt H (C.idOf b) (insert (C.idOf b) T) := by
  rw [turn]
  constructor
  · rintro ⟨j, hj, hf, hn⟩
    refine ⟨C.name j, ha ▸ (C.arc i j).mp hj, ?_⟩
    rw [C.lookup]
    exact ⟨hf,hn⟩
  · rintro ⟨b, hb, hf, hn⟩
    have he := C.lift_arc hG hb
    rw [C.index ha] at he
    exact ⟨C.idOf b, he, hf, hn⟩

private def parallel (C : Coding G H) (S : Finset (Fin G.n)) (T : Finset (Fin H.n)) : Prop :=
  G.start ∈ S ∧ ∀ u v, retained G u v → (v ∈ S ↔ C.idOf (dest G u v) ∈ T)

private theorem advance {C : Coding G H} {S : Finset (Fin G.n)} {T : Finset (Fin H.n)}
    (h : parallel C S T) {p v : Fin G.n} (he : retained G p v) (hn : ¬splitSink G v) :
    parallel C (insert v S) (insert (C.idOf (dest G p v)) T) := by
  refine ⟨Finset.mem_insert_of_mem h.1, ?_⟩
  intro u w hw
  have eq : C.idOf (dest G u w) = C.idOf (dest G p v) ↔ w = v := by
    constructor
    · intro hh
      have h' := congrArg C.name hh
      rw [C.read (live_dest hw), C.read (live_dest he), dest_eq_old.mpr ⟨rfl,hn⟩] at h'
      exact (dest_eq_old.mp h').1
    · rintro rfl
      simp [dest,hn]
  rw [Finset.mem_insert, Finset.mem_insert, eq, h.2 u w hw]

/-- Once a first exit has been taken there is no return to the old start.
The invariant records matching histories before a move. At a split sink
both games immediately end, so no matching of the dormant copies is needed. -/
private theorem afterExit (hG : OriginalClass G) (C : Coding G H)
    (fuel : ℕ) (p v : Fin G.n) (S : Finset (Fin G.n)) (T : Finset (Fin H.n))
    (hp : parallel C S T) (he : retained G p v) (hf : v ∉ S) (hlen : G.n ≤ S.card + fuel) :
    winAt G v (insert v S) ↔
      winAt H (C.idOf (dest G p v)) (insert (C.idOf (dest G p v)) T) := by
  induction fuel generalizing p v S T with
  | zero =>
    have h := capacity G (insert v S)
    rw [Finset.card_insert_of_notMem hf] at h
    omega
  | succ fuel ih =>
    rw [turn, turnLabel hG C (C.read (live_dest he))]
    by_cases hs : splitSink G v
    · refine ⟨?_,?_⟩
      · rintro ⟨w,ha,_⟩
        exact (sink hG hs w ha).elim
      · rintro ⟨b,hb,_⟩
        rw [dest, if_pos hs] at hb
        exact (no_exit_leaf p v b hb).elim
    · have hp' := advance hp he hs
      have hlen' : G.n ≤ (insert v S).card + fuel := by
        rw [Finset.card_insert_of_notMem hf]
        omega
      have hv := he.2.2
      have hr : reach G v := Relation.ReflTransGen.tail he.1 he.2
      have hv' : dest G p v = .old v := dest_eq_old.mpr ⟨rfl,hs⟩
      constructor
      · rintro ⟨w,ha,hw,hn⟩
        have he' : retained G v w := ⟨hr, ha, fun h => hw (by rw [h]; exact hp'.1)⟩
        refine ⟨dest G v w, ?_, ?_, ?_⟩
        · rw [hv', edge_from_old]
          exact .inr ⟨w,he',fun h => hv h.1,rfl⟩
        · exact mt (hp'.2 v w he').mpr hw
        · exact mt (ih v w _ _ hp' he' hw hlen').mpr hn
      · rintro ⟨b,hb,hf',hn⟩
        rw [hv', edge_from_old] at hb
        rcases hb with ⟨h,_⟩|⟨w,he',_,rfl⟩
        · exact (hv h).elim
        · have hw := mt (hp'.2 v w he').mp hf'
          exact ⟨w, he'.2.1, hw, mt (ih v w _ _ hp' he' hw hlen').mp hn⟩

private def outside (b : Label G) : Prop :=
  b = .start ∨ b = .old G.start ∨ b = .x ∨ b = .y

private theorem fresh {C : Coding G H} {T : Finset (Fin H.n)}
    (ht : ∀ i ∈ T, outside (C.name i)) {u v : Fin G.n} (he : retained G u v) :
    C.idOf (dest G u v) ∉ T := by
  intro hin
  have h := ht _ hin
  rw [C.read (live_dest he)] at h
  rcases h with h|h|h|h
  · unfold dest at h
    split at h <;> cases h
  · exact dst_ne_root he h
  · exact dst_ne_x G u v h
  · exact dst_ne_y G u v h

private theorem firstExit (hG : OriginalClass G) (C : Coding G H)
    {T : Finset (Fin H.n)} (ht : ∀ i ∈ T, outside (C.name i))
    {v : Fin G.n} (he : step G G.start v) :
    winAt G v (insert v {G.start}) ↔
      winAt H (C.idOf (dest G G.start v)) (insert (C.idOf (dest G G.start v)) T) := by
  have hp : parallel C {G.start} T := by
    refine ⟨Finset.mem_singleton_self _,fun u w h => ?_⟩
    exact iff_of_false (by simp [h.2.2]) (fresh ht h)
  exact afterExit hG C G.n _ _ _ _ hp (retained_start.mpr he) (by simp [he.2]) (by omega)

private theorem detour (hG : OriginalClass G) (C : Coding G H)
    (hf : fork G) (T : Finset (Fin H.n)) (ht : ∀ i ∈ T, C.name i = .start ∨ C.name i = .old G.start) :
    ¬ winAt H (C.idOf .x) (insert (C.idOf .x) T) ↔
      ∃ v, step G G.start v ∧ divert G v ∧ ¬ winAt G v (insert v {G.start}) := by
  have hx : C.name (C.idOf .x) = .x := C.read (a := .x) hf
  have hy : C.name (C.idOf .y) = .y := C.read (a := .y) hf
  let U := insert (C.idOf .x) T
  have fr : C.idOf .y ∉ U := by
    intro hh
    rcases Finset.mem_insert.mp hh with h | h
    · rw [h,hx] at hy; cases hy
    · have := ht _ h
      simp [hy] at this
  have ht' : ∀ i ∈ insert (C.idOf .y) U, outside (C.name i) := by
    intro i hi
    simp only [U, Finset.mem_insert] at hi
    rcases hi with rfl|rfl|hi
    · exact .inr (.inr (.inr hy))
    · exact .inr (.inr (.inl hx))
    · rcases ht i hi with h|h
      · exact .inl h
      · exact .inr (.inl h)
  have flip : winAt H (C.idOf .x) U ↔ ¬ winAt H (C.idOf .y) (insert (C.idOf .y) U) := by
    rw [turnLabel hG C hx]
    constructor
    · rintro ⟨b,hb,_,hn⟩
      obtain ⟨_,rfl⟩ := edge_from_x.mp hb
      exact hn
    · intro hn
      exact ⟨.y, edge_y hf, fr, hn⟩
  change ¬ winAt H (C.idOf .x) U ↔ _
  rw [flip, not_not, turnLabel hG C hy]
  constructor
  · rintro ⟨b,hb,_,hn⟩
    obtain ⟨v,he,hd,rfl⟩ := edge_from_y.mp hb
    exact ⟨v, he, hd, mt (firstExit hG C ht' he).mp hn⟩
  · rintro ⟨v,he,hd,hn⟩
    exact ⟨_, edge_from_y.mpr ⟨v,he,hd,rfl⟩, fresh ht' (retained_start.mpr he),
      mt (firstExit hG C ht' he).mpr hn⟩

private theorem oldStart (hG : OriginalClass G) (C : Coding G H)
    (T : Finset (Fin H.n)) (ht : ∀ i ∈ T, C.name i = .start ∨ C.name i = .old G.start) :
    winAt H (C.idOf (.old G.start)) T ↔ Winning G := by
  have ht' : ∀ i ∈ T, outside (C.name i) := by
    intro i hi
    rcases ht i hi with h|h
    · exact .inl h
    · exact .inr (.inl h)
  change _ ↔ winAt G G.start {G.start}
  rw [turnLabel hG C (C.read (live_base G)), turn G]
  constructor
  · rintro ⟨b,hb,_,hn⟩
    rcases edge_from_old.mp hb with ⟨_,hf,rfl⟩ | ⟨v,he,_,rfl⟩
    · obtain ⟨v,he,_,hn'⟩ := (detour hG C hf T ht).mp hn
      exact ⟨v, he.1, by simp [he.2], hn'⟩
    · exact ⟨v, he.2.1, by simp [he.2.2], mt (firstExit hG C ht' he.2).mp hn⟩
  · rintro ⟨v,ha,hv,hn⟩
    have he : step G G.start v := ⟨ha, fun h => hv (Finset.mem_singleton.mpr h)⟩
    by_cases hd : divert G v
    · have hx : C.name (C.idOf .x) = .x := C.read (a := .x) hd.1
      have fr : C.idOf .x ∉ T := by
        intro h
        have := ht _ h
        simp [hx] at this
      exact ⟨.x, edge_x hd.1, fr, (detour hG C hd.1 T ht).mpr ⟨v, he, hd, hn⟩⟩
    · exact ⟨_, edge_from_old.mpr (.inr ⟨v, retained_start.mpr he, fun h => hd h.2, rfl⟩),
        fresh ht' (retained_start.mpr he), mt (firstExit hG C ht' he).mpr hn⟩

theorem winner (hG : OriginalClass G) (C : Coding G H) : Winning H ↔ ¬ Winning G := by
  let root := C.idOf (.old G.start)
  have hr : C.name root = .old G.start := C.read (live_base G)
  have hf : root ∉ ({H.start} : Finset _) := by
    intro hin
    rw [Finset.mem_singleton.mp hin, C.start] at hr
    cases hr
  have h := oldStart hG C (insert root {H.start}) (by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact .inr hr
    · exact .inl C.start)
  change winAt H H.start {H.start} ↔ _
  rw [turnLabel hG C C.start]
  constructor
  · rintro ⟨b,hb,_,hn⟩
    obtain rfl := (edge_from_s (G := G)).mp hb
    exact mt h.mpr hn
  · exact fun hn => ⟨_,edge_s G,hf,mt h.mp hn⟩

end Lax366914Proofs.OneExit
