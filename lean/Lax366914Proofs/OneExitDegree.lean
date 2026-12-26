import Lax366914Proofs.OneExitNames

/-! Degree accounting for Proposition 2. Restriction to reachable
vertices gives every surviving vertex except the old start an
incoming arc. A three-entry vertex therefore has no exits. -/

namespace Lax366914Proofs.OneExit
open Lax366914.Geography
open scoped Classical

variable {G H : Input} {u v : Fin G.n} {i : Fin H.n}

private theorem incoming (C : Coding G H) (s : Finset (Label G))
    (cover : ∀ a, edge G a (C.name i) → a ∈ s) : indegree H i ≤ s.card := by
  unfold indegree
  rw [← Finset.card_image_of_injective _ C.inj]
  apply Finset.card_le_card
  intro a h
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
  exact cover _ ((C.arc _ _).mp (Finset.mem_filter.mp hj).2)

private theorem outgoing (C : Coding G H) (s : Finset (Label G))
    (cover : ∀ b, edge G (C.name i) b → b ∈ s) : outdegree H i ≤ s.card := by
  unfold outdegree
  rw [← Finset.card_image_of_injective _ C.inj]
  apply Finset.card_le_card
  intro b h
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
  exact cover _ ((C.arc _ _).mp (Finset.mem_filter.mp hj).2)

theorem degrees_start (C : Coding G H) : indegree H H.start = 0 ∧ outdegree H H.start = 1 := by
  have h : indegree H H.start ≤ (∅ : Finset (Label G)).card := by
    apply incoming C
    rw [C.start]
    rintro a (⟨_,he⟩|⟨_,⟨_,he⟩|⟨_,he⟩⟩|⟨u,v,_,_,he⟩)
    · cases he
    · cases he
    · cases he
    · unfold dest at he; split at he <;> cases he
  have hh : outdegree H H.start ≤ ({.old G.start} : Finset (Label G)).card := by
    apply outgoing C
    rw [C.start]
    exact fun b hb => Finset.mem_singleton.mpr (edge_from_s.mp hb)
  have he : H.arc H.start (C.idOf (.old G.start)) := by
    rw [C.arc,C.start,C.read (live_base G)]
    exact edge_s _
  exact ⟨Nat.eq_zero_of_le_zero (by simpa using h),
    le_antisymm (by simpa using hh) (pos_out he)⟩

private theorem degrees_root (hG : OriginalClass G) (C : Coding G H)
    (hi : C.name i = .old G.start) : indegree H i ≤ 1 ∧ outdegree H i ≤ 2 := by
  constructor
  · refine le_trans (incoming C {.start} ?_) (by simp)
    rw [hi]
    rintro a (⟨rfl,_⟩|⟨_,⟨_,he⟩|⟨_,he⟩⟩|⟨u,v,h,_,he⟩)
    · simp
    · cases he
    · cases he
    · exact (dst_ne_root h he.symm).elim
  · by_cases hf : fork G
    · obtain ⟨a,b,c,_,_,_,_,hb,_,hc,hall⟩ := three_exits hf
      refine le_trans (outgoing C {.x,dest G G.start a} ?_) Finset.card_le_two
      rw [hi]
      intro d hd
      rcases edge_from_old.mp hd with ⟨_,_,rfl⟩ | ⟨v,he,hn,rfl⟩
      · simp
      rcases hall v he.2 with rfl|rfl|rfl
      · simp
      · exact (hn ⟨rfl,hb⟩).elim
      · exact (hn ⟨rfl,hc⟩).elim
    · refine le_trans (outgoing C ((exits G).image (dest G G.start)) ?_)
        (le_trans Finset.card_image_le ?_)
      · rw [hi]
        intro d hd
        rcases edge_from_old.mp hd with ⟨_,hf',_⟩ | ⟨v,he,_,rfl⟩
        · exact (hf hf').elim
        exact Finset.mem_image.mpr ⟨v,mem_exits.mpr he.2,rfl⟩
      · have h := exits_sub G
        have hd := hG.2.2 G.start
        unfold fork at hf
        omega

private theorem degrees_x (C : Coding G H) (hi : C.name i = .x) :
    indegree H i ≤ 1 ∧ outdegree H i ≤ 1 := by
  constructor
  · refine le_trans (incoming C {.old G.start} ?_) (by simp)
    rw [hi]
    rintro a (⟨_,he⟩|⟨_,⟨rfl,_⟩|⟨_,he⟩⟩|⟨u,v,_,_,he⟩)
    · cases he
    · simp
    · cases he
    · exact (dst_ne_x _ _ _ he.symm).elim
  · refine le_trans (outgoing C {.y} ?_) (by simp)
    rw [hi]
    exact fun _ h => Finset.mem_singleton.mpr (edge_from_x.mp h).2

private theorem degrees_y (C : Coding G H) (hi : C.name i = .y) :
    indegree H i ≤ 1 ∧ outdegree H i ≤ 2 := by
  have hf : fork G := show live G .y from hi ▸ C.used i
  constructor
  · refine le_trans (incoming C {.x} ?_) (by simp)
    rw [hi]
    rintro a (⟨_,he⟩|⟨_,⟨_,he⟩|⟨rfl,_⟩⟩|⟨u,v,_,_,he⟩)
    · cases he
    · cases he
    · simp
    · exact (dst_ne_y _ _ _ he.symm).elim
  · obtain ⟨a,b,c,_,_,ha,_,_,_,_,hall⟩ := three_exits hf
    refine le_trans (outgoing C {dest G G.start b,dest G G.start c} ?_) Finset.card_le_two
    rw [hi]
    intro d hd
    obtain ⟨v,he,hv,rfl⟩ := edge_from_y.mp hd
    rcases hall v he with rfl|rfl|rfl
    · exact (ha hv).elim
    · simp
    · simp

private theorem degrees_leaf (C : Coding G H) (hi : C.name i = .leaf u v) :
    indegree H i ≤ 1 ∧ outdegree H i ≤ 0 := by
  constructor
  · refine le_trans (incoming C {src G u v} ?_) (by simp)
    rw [hi]
    rintro a (⟨_,he⟩|⟨_,⟨_,he⟩|⟨_,he⟩⟩|⟨p,q,_,rfl,he⟩)
    · cases he
    · cases he
    · cases he
    · obtain ⟨rfl,rfl⟩ := (dest_eq_leaf.mp he.symm).1
      simp
  · refine le_trans (outgoing C ∅ ?_) (by simp)
    rw [hi]
    exact fun d h => (no_exit_leaf _ _ d h).elim

private theorem degrees_old (hG : OriginalClass G) (C : Coding G H)
    (hi : C.name i = .old v) (hne : v ≠ G.start) :
    indegree H i ≤ 2 ∧ outdegree H i ≤ 2 ∧ indegree H i + outdegree H i ≤ 3 := by
  have present : live G (.old v) := hi ▸ C.used i
  obtain ⟨hr,hn⟩ := show reach G v ∧ ¬ splitSink G v from present
  have hin : indegree H i ≤ (pred G v).card := by
    refine le_trans (incoming C ((pred G v).image fun p => src G p v) ?_) Finset.card_image_le
    rw [hi]
    rintro a (⟨_,he⟩ | ⟨_,⟨_,he⟩|⟨_,he⟩⟩ | ⟨p,q,h,rfl,he⟩)
    · exact (hne (Label.old.inj he)).elim
    · cases he
    · cases he
    · obtain rfl := (dest_eq_old.mp he.symm).1
      exact Finset.mem_image.mpr ⟨p,mem_pred.mpr h,rfl⟩
  have hout : outdegree H i ≤ outdegree G v := by
    refine le_trans (outgoing C ((Finset.univ.filter (G.arc v)).image (dest G v)) ?_)
      Finset.card_image_le
    rw [hi]
    intro a ha
    rcases edge_from_old.mp ha with ⟨h,_,_⟩ | ⟨w,h,_,rfl⟩
    · exact (hne h).elim
    exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2.1⟩,rfl⟩
  have hs := pred_sub G v
  have hp := pos_in hr hne
  have hd := hG.2.2 v
  unfold splitSink at hn
  omega

theorem degrees (hG : OriginalClass G) (C : Coding G H) (i : Fin H.n) :
    indegree H i ≤ 2 ∧ outdegree H i ≤ 2 ∧ indegree H i + outdegree H i ≤ 3 := by
  cases hi : C.name i with
  | start =>
    have h := C.inj (hi.trans C.start.symm)
    subst i
    obtain ⟨hin,hout⟩ := degrees_start C
    omega
  | x =>
    obtain ⟨hin,hout⟩ := degrees_x C hi
    omega
  | y =>
    obtain ⟨hin,hout⟩ := degrees_y C hi
    omega
  | leaf u v =>
    obtain ⟨hin,hout⟩ := degrees_leaf C hi
    omega
  | old v =>
    by_cases h : v = G.start
    · subst v
      obtain ⟨hin,hout⟩ := degrees_root hG C hi
      omega
    · exact degrees_old hG C hi h

end Lax366914Proofs.OneExit
