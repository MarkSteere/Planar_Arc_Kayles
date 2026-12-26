import PAK.SinkSource
import PAK.Posts

/-! The two new moves from the former sink restore value zero. All other
old vertices retain their option values by induction on remaining rounds.
This also covers the one-vertex source, where the sink is the start. -/
namespace PAK.Sink
open Lax366914.Geography PAK.Subdivision
open Lax783278.Grundy (mex)
open scoped Classical
attribute [local simp] inj_old old_a old_b a_old b_old ab ba

variable (D : Input) (v : Fin D.n)
local notation "E" => extend D v

private theorem next_win (r : ℕ) (x : Fin D.n) (S : Finset (Fin D.n)) :
    WinningAfter D (r+1) x S ↔
      ∃ y, D.arc x y ∧ y ∉ S ∧ ¬ WinningAfter D r y (insert y S) := by
  rw [WinningAfter]
  simp only [moves, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨_,y⟩,⟨rfl,h,hy⟩,w⟩
    exact ⟨y,h,hy,w⟩
  · rintro ⟨y,h,hy,w⟩
    exact ⟨(x,y),⟨rfl,h,hy⟩,w⟩

private theorem zero (r : ℕ) (x : Fin D.n) (S : Finset (Fin D.n))
    (h : ¬ WinningAfter D r x S) : (treeAfter D r x S).value = 0 :=
  not_ne_iff.mp (fun w => h ((Posts.geography_win_after D r x S).mpr w))

private theorem original_zero (hs : outdegree D v = 0) (r : ℕ) (S : Finset (Fin D.n)) :
    (treeAfter D r v S).value = 0 := by
  apply zero
  cases r with
  | zero => simp [WinningAfter]
  | succ r =>
    rw [next_win]
    exact fun ⟨z,h,_⟩ => no_exits _ _ hs z h

private theorem beyond (r : ℕ) (S : Finset (Fin (D.n+2))) (ha : a D.n ∈ S) :
    ¬ WinningAfter (E) r (b D.n) S := by
  cases r with
  | zero => simp [WinningAfter]
  | succ r =>
    rw [next_win]
    rintro ⟨z,h,hz,_⟩
    exact hz (((arc_b D v z).mp h).symm ▸ ha)

private theorem extended_zero (hs : outdegree D v = 0) (r : ℕ) (S : Finset (Fin D.n)) :
    (treeAfter (E) (r+2) (old v) (S.image old)).value = 0 := by
  apply zero
  rw [next_win]
  rintro ⟨z,h,_,lose⟩
  obtain rfl := (arc_sink D v hs z).mp h
  apply lose
  rw [next_win]
  exact ⟨b D.n, (arc_a D v _).mpr rfl, by simp,
    beyond D v r _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩

private theorem options (r : ℕ) (x : Fin D.n) (S : Finset (Fin D.n)) (k : ℕ) :
    k ∈ (moves D x S).image (fun e => (treeAfter D r e.2 (insert e.2 S)).value) ↔
      ∃ y, D.arc x y ∧ y ∉ S ∧ (treeAfter D r y (insert y S)).value = k := by
  simp only [Finset.mem_image, moves, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨_,y⟩,⟨rfl,h,hy⟩,eq⟩
    exact ⟨y,h,hy,eq⟩
  · rintro ⟨y,h,hy,eq⟩
    exact ⟨(x,y),⟨rfl,h,hy⟩,eq⟩

theorem value_after (hs : outdegree D v = 0) (r : ℕ) (x : Fin D.n)
    (S : Finset (Fin D.n)) (hr : D.n < S.card + r) :
    (treeAfter (E) (r+2) (old x) (S.image old)).value = (treeAfter D r x S).value := by
  induction r generalizing x S with
  | zero =>
    have upper := Finset.card_le_univ S
    rw [Fintype.card_fin] at upper
    omega
  | succ r ih =>
    by_cases eq : x = v
    · subst x
      exact (extended_zero D v hs _ S).trans (original_zero D v hs _ S).symm
    have child (y : Fin D.n) (hy : y ∉ S) :
        (treeAfter (E) (r+2) (old y) (insert (old y) (S.image old))).value =
        (treeAfter D r y (insert y S)).value := by
      rw [← Finset.image_insert]
      exact ih y _ (by rw [Finset.card_insert_of_notMem hy]; omega)
    rw [treeAfter,treeAfter,Posts.value_branch,Posts.value_branch]
    apply congrArg mex
    ext k
    rw [options,options]
    constructor
    · rintro ⟨j,h,hj,ej⟩
      rcases (arc_old D v x j).mp h with ⟨y,hxy,rfl⟩|⟨eq',_⟩
      · have hy : y ∉ S := by simpa using hj
        exact ⟨y,hxy,hy,(child y hy).symm.trans ej⟩
      · exact (eq eq').elim
    · rintro ⟨y,h,hy,ey⟩
      exact ⟨old y,(arc_old D v x _).mpr (.inl ⟨y,h,rfl⟩),by simp [hy],(child y hy).trans ey⟩

theorem value_eq (hs : outdegree D v = 0) : value (E) = value D := by
  have h := value_after D v hs D.n D.start {D.start} (by simp)
  rw [Finset.image_singleton] at h
  exact h

theorem winning_iff (hs : outdegree D v = 0) : Winning (E) ↔ Winning D := by
  rw [Posts.winning_iff, Posts.winning_iff, Posts.initial, Posts.initial, value_eq D v hs]

end PAK.Sink
