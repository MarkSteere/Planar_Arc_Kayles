import Lax366914Proofs.OneExitBase
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

namespace Lax366914Proofs.OneExit
open Lax366914.Geography
open scoped Classical

variable {G : Input} {u v : Fin G.n}

theorem mem_pred : u ∈ pred G v ↔ retained G u v := by simp [pred]

theorem mem_exits : v ∈ exits G ↔ step G G.start v := by simp [exits]

theorem retained_start : retained G G.start v ↔ step G G.start v :=
  ⟨And.right, fun h => ⟨.refl,h⟩⟩

theorem pred_sub (G : Input) (v : Fin G.n) : (pred G v).card ≤ indegree G v := by
  apply Finset.card_le_card
  intro u h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_pred.mp h).2.1⟩

theorem exits_sub (G : Input) : (exits G).card ≤ outdegree G G.start := by
  apply Finset.card_le_card
  intro v h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_exits.mp h).1⟩

theorem pos_out (h : G.arc u v) : 1 ≤ outdegree G u :=
  Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

theorem pos_in (h : reach G v) (hne : v ≠ G.start) : 1 ≤ indegree G v := by
  obtain ⟨u,hu,he⟩ := (Relation.ReflTransGen.cases_tail h).resolve_left hne
  exact le_trans (Finset.card_pos.mpr ⟨u,mem_pred.mpr ⟨hu,he⟩⟩) (pred_sub _ _)

theorem sink (hG : OriginalClass G) (ht : splitSink G u) (v : Fin G.n) : ¬ G.arc u v := by
  intro h
  have hp := pos_out h
  have hi := pred_sub G u
  have hd := hG.2.2 u
  unfold splitSink at ht
  omega

theorem start_unsplit (G : Input) : ¬ splitSink G G.start := by
  have e : pred G G.start = ∅ := by
    ext u
    simp [mem_pred, retained, step]
  simp [splitSink,e]

theorem live_base (G : Input) : live G (.old G.start) := ⟨.refl,start_unsplit G⟩

theorem live_old (hG : OriginalClass G) (h : retained G u v) : live G (.old u) :=
  ⟨h.1,fun hs => sink hG hs v h.2.1⟩

theorem live_dest (h : retained G u v) : live G (dest G u v) := by
  unfold dest
  split
  · exact ⟨h,by assumption⟩
  · exact ⟨Relation.ReflTransGen.tail h.1 h.2,by assumption⟩

theorem live_src (hG : OriginalClass G) (h : retained G u v) : live G (src G u v) := by
  unfold src
  split
  · next he => exact he.2.1
  · exact live_old hG h

theorem live_edge (hG : OriginalClass G) {a b : Label G} (h : edge G a b) :
    live G a ∧ live G b := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hf,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ | ⟨u,v,he,rfl,rfl⟩
  · exact ⟨True.intro,live_base _⟩
  · exact ⟨live_base _,hf⟩
  · exact ⟨hf,hf⟩
  · exact ⟨live_src hG he,live_dest he⟩

theorem dest_eq_old {w : Fin G.n} :
    dest G u v = .old w ↔ v = w ∧ ¬ splitSink G v := by
  by_cases h : splitSink G v <;> simp [dest,h]

theorem dest_eq_leaf {a b : Fin G.n} :
    dest G u v = .leaf a b ↔ (u = a ∧ v = b) ∧ splitSink G v := by
  by_cases h : splitSink G v <;> simp [dest,h]

theorem dst_ne_root (he : retained G u v) : dest G u v ≠ .old G.start :=
  fun h => he.2.2 (dest_eq_old.mp h).1

theorem dst_ne_x (G : Input) (u v : Fin G.n) : dest G u v ≠ .x := by
  unfold dest
  split <;> simp

theorem dst_ne_y (G : Input) (u v : Fin G.n) : dest G u v ≠ .y := by
  unfold dest
  split <;> simp

theorem src_eq_old {w : Fin G.n} :
    src G u v = .old w ↔ u = w ∧ ¬ (u = G.start ∧ divert G v) := by
  by_cases h : u = G.start ∧ divert G v <;> simp [src,h]

theorem src_eq_y : src G u v = .y ↔ u = G.start ∧ divert G v := by
  by_cases h : u = G.start ∧ divert G v <;> simp [src,h]

theorem src_d (h : divert G v) : src G G.start v = .y :=
  src_eq_y.mpr ⟨rfl,h⟩

theorem dst_inj (G : Input) (u : Fin G.n) : Function.Injective (dest G u) := by
  intro v w h
  unfold dest at h
  split at h <;> split at h <;> cases h <;> rfl

theorem edge_s (G : Input) : edge G .start (.old G.start) := .inl ⟨rfl,rfl⟩

theorem edge_x (hf : fork G) : edge G (.old G.start) .x := .inr (.inl ⟨hf,.inl ⟨rfl,rfl⟩⟩)

theorem edge_y (hf : fork G) : edge G .x .y := .inr (.inl ⟨hf,.inr ⟨rfl,rfl⟩⟩)

theorem direct (h : retained G u v) : edge G (src G u v) (dest G u v) :=
  .inr (.inr ⟨u,v,h,rfl,rfl⟩)

theorem edge_from_s {b : Label G} : edge G .start b ↔ b = .old G.start := by
  constructor
  · rintro (⟨_,rfl⟩|⟨_,⟨h,_⟩|⟨h,_⟩⟩|⟨u,v,_,h,_⟩)
    · rfl
    · cases h
    · cases h
    · unfold src at h
      split at h <;> cases h
  · rintro rfl; exact edge_s G

theorem edge_from_x {b : Label G} : edge G .x b ↔ fork G ∧ b = .y := by
  constructor
  · rintro (⟨h,_⟩|⟨hf,⟨h,_⟩|⟨_,rfl⟩⟩|⟨u,v,_,h,_⟩)
    · cases h
    · cases h
    · exact ⟨hf,rfl⟩
    · unfold src at h
      split at h <;> cases h
  · rintro ⟨hf,rfl⟩; exact edge_y hf

theorem edge_from_y {b : Label G} : edge G .y b ↔
    ∃ v, step G G.start v ∧ divert G v ∧ b = dest G G.start v := by
  constructor
  · rintro (⟨h,_⟩|⟨_,⟨h,_⟩|⟨h,_⟩⟩|⟨u,v,he,h,rfl⟩)
    · cases h
    · cases h
    · cases h
    · obtain ⟨rfl,hv⟩ := src_eq_y.mp h.symm
      exact ⟨v,he.2,hv,rfl⟩
  · rintro ⟨v,hv,hd,rfl⟩
    rw [← src_d hd]
    exact direct (retained_start.mpr hv)

theorem edge_from_old {b : Label G} : edge G (.old u) b ↔
    (u = G.start ∧ fork G ∧ b = .x) ∨
    ∃ v, retained G u v ∧ ¬ (u = G.start ∧ divert G v) ∧ b = dest G u v := by
  constructor
  · rintro (⟨h,_⟩|⟨hf,⟨h,rfl⟩|⟨h,_⟩⟩|⟨p,v,he,h,rfl⟩)
    · cases h
    · exact .inl ⟨Label.old.inj h,hf,rfl⟩
    · cases h
    · obtain ⟨rfl,hv⟩ := src_eq_old.mp h.symm
      exact .inr ⟨v,he,hv,rfl⟩
  · rintro (⟨rfl,hf,rfl⟩|⟨v,he,hd,rfl⟩)
    · exact edge_x hf
    · exact .inr (.inr ⟨u,v,he,(src_eq_old.mpr ⟨rfl,hd⟩).symm,rfl⟩)

theorem no_exit_leaf (u v : Fin G.n) (b : Label G) : ¬ edge G (.leaf u v) b := by
  rintro (⟨h,_⟩|⟨_,⟨h,_⟩|⟨h,_⟩⟩|⟨p,q,_,h,_⟩)
  · cases h
  · cases h
  · cases h
  · unfold src at h
    split at h <;> cases h

/-- The least exit remains in place. The two others are diverted together. -/
theorem three_exits (hf : fork G) :
    ∃ a b c : Fin G.n, b ≠ c ∧ step G G.start a ∧ ¬ divert G a ∧
      step G G.start b ∧ divert G b ∧ step G G.start c ∧ divert G c ∧
      ∀ v, step G G.start v → v = a ∨ v = b ∨ v = c := by
  have hp : (exits G).Nonempty := Finset.card_pos.mp (by rw [show (exits G).card = 3 from hf]; decide)
  let a := (exits G).min' hp
  have ha : a ∈ exits G := Finset.min'_mem _ _
  have low : ∀ v ∈ exits G, a ≤ v := fun v hv => Finset.min'_le _ v hv
  have hn : ¬ divert G a := by
    rintro ⟨_,b,hb,lt⟩
    exact (low b (mem_exits.mpr hb)).not_gt lt
  have htwo : ((exits G).erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha,show (exits G).card = 3 from hf]
  obtain ⟨b,c,bc,hbc⟩ := Finset.card_eq_two.mp htwo
  have hd : ∀ v ∈ ({b,c} : Finset _), step G G.start v ∧ divert G v := by
    intro v hv
    rw [← hbc,Finset.mem_erase] at hv
    exact ⟨mem_exits.mp hv.2,hf,a,mem_exits.mp ha,lt_of_le_of_ne (low v hv.2) hv.1.symm⟩
  obtain ⟨hb,hdb⟩ := hd b (by simp)
  obtain ⟨hc,hdc⟩ := hd c (by simp)
  refine ⟨a,b,c,bc,mem_exits.mp ha,hn,hb,hdb,hc,hdc,?_⟩
  intro v hv
  by_cases he : v = a
  · exact .inl he
  · have hx := Finset.mem_erase.mpr ⟨he,mem_exits.mpr hv⟩
    rw [hbc,Finset.mem_insert,Finset.mem_singleton] at hx
    exact .inr hx

end Lax366914Proofs.OneExit
