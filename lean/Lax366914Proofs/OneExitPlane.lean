import Lax366914Proofs.OneExitNames
import Lax366914Proofs.Insert

/-! Planarity of the three local changes in Proposition 2.
First delete the three-entry sinks, then attach one new endpoint for
each arriving arc. Split the start fork by W and D. Finally attach
the new start by a single pendant edge. -/

namespace Lax366914Proofs.OneExit
open Lax366914.Geography Lax68.Planar
open scoped Classical

namespace Plane
variable {G : Input} {S : Finset (Fin G.n × Fin G.n)} {a b : Label G}

private def first (G : Input) (S : Finset (Fin G.n × Fin G.n)) : SimpleGraph (Label G) :=
  SimpleGraph.fromRel fun a b => ∃ u v, retained G u v ∧
    (splitSink G v → (u,v) ∈ S) ∧ a = .old u ∧ b = dest G u v

private theorem first_empty (hG : OriginalClass G) : IsPlanar (first G ∅) := by
  refine Geo.extend hG.1 Label.old (fun _ _ h => Label.old.inj h) ?_
  rintro a b ⟨hne,⟨u,v,he,h,rfl,rfl⟩ | ⟨u,v,he,h,rfl,rfl⟩⟩
  · have hu : ¬ splitSink G v := fun hv => Finset.notMem_empty _ (h hv)
    rw [dest,if_neg hu] at hne ⊢
    exact ⟨u,v,⟨fun eq => hne (congrArg Label.old eq),.inl he.2.1⟩,rfl,rfl⟩
  · have hu : ¬ splitSink G v := fun hv => Finset.notMem_empty _ (h hv)
    rw [dest,if_neg hu] at hne ⊢
    exact ⟨v,u,⟨fun eq => hne (congrArg Label.old eq),.inr he.2.1⟩,rfl,rfl⟩

private theorem first_add (u v : Fin G.n) (h : IsPlanar (first G S)) :
    IsPlanar (first G (insert (u,v) S)) := by
  refine Geo.pendant (x := .old u) (y := .leaf u v) h (by simp) ?_ ?_
  · rintro a b ⟨hne,⟨i,j,he,hl,rfl,rfl⟩ | ⟨i,j,he,hl,rfl,rfl⟩⟩ ha hb
    · refine ⟨hne,.inl ⟨i,j,he,?_,rfl,rfl⟩⟩
      intro hs
      exact (Finset.mem_insert.mp (hl hs)).resolve_left
        (fun eq => hb (dest_eq_leaf.mpr ⟨Prod.mk.inj eq,hs⟩))
    · refine ⟨hne,.inr ⟨i,j,he,?_,rfl,rfl⟩⟩
      intro hs
      exact (Finset.mem_insert.mp (hl hs)).resolve_left
        (fun eq => ha (dest_eq_leaf.mpr ⟨Prod.mk.inj eq,hs⟩))
  · rintro b ⟨_,⟨i,j,_,_,he,_⟩ | ⟨i,j,_,_,rfl,he⟩⟩
    · cases he
    · exact congrArg Label.old (dest_eq_leaf.mp he.symm).1.1

private theorem first_planar (hG : OriginalClass G) (S : Finset (Fin G.n × Fin G.n)) :
    IsPlanar (first G S) := by
  induction S using Finset.induction_on with
  | empty => exact first_empty hG
  | @insert e S _ ih => exact first_add e.1 e.2 ih

private theorem neighbor (ha : (first G Finset.univ).Adj (.old G.start) a) :
    ∃ v, step G G.start v ∧ a = dest G G.start v := by
  rcases ha.2 with ⟨u,v,he,_,eq,rfl⟩ | ⟨u,v,he,_,_,eq⟩
  · obtain rfl := Label.old.inj eq
    exact ⟨v,he.2,rfl⟩
  · exact (dst_ne_root he eq.symm).elim

private theorem neighbor_of {v : Fin G.n} (hv : step G G.start v) :
    (first G Finset.univ).Adj (.old G.start) (dest G G.start v) := by
  have he := retained_start.mpr hv
  exact ⟨(dst_ne_root he).symm,.inl ⟨_,_,he,fun _ => Finset.mem_univ _,rfl,rfl⟩⟩

private def middle (G : Input) : SimpleGraph (Label G) := SimpleGraph.fromRel fun a b =>
  (fork G ∧ a = .old G.start ∧ b = .y) ∨
    ∃ u v, retained G u v ∧ a = src G u v ∧ b = dest G u v

private theorem middle_old (h : (middle G).Adj a b) (ha : a ≠ .y) (hb : b ≠ .y) :
    (first G Finset.univ).Adj a b := by
  rcases h.2 with (⟨_,_,rfl⟩|⟨u,v,he,rfl,rfl⟩) | (⟨_,_,rfl⟩|⟨u,v,he,rfl,rfl⟩)
  · exact (hb rfl).elim
  · refine ⟨h.1,.inl ⟨u,v,he,fun _ => Finset.mem_univ _,?_,rfl⟩⟩
    exact src_eq_old.mpr ⟨rfl,fun hs => ha (src_eq_y.mpr hs)⟩
  · exact (ha rfl).elim
  · refine ⟨h.1,.inr ⟨u,v,he,fun _ => Finset.mem_univ _,?_,rfl⟩⟩
    exact src_eq_old.mpr ⟨rfl,fun hs => hb (src_eq_y.mpr hs)⟩

private theorem middle_planar (hG : OriginalClass G) : IsPlanar (middle G) := by
  have hp := first_planar hG Finset.univ
  by_cases hf : fork G
  · obtain ⟨u,v,w,hvw,_,hu,hv,_,hw,_,hall⟩ := three_exits hf
    refine Geo.wedge (y := .y) hp (neighbor_of hv) (neighbor_of hw)
      ((dst_inj G G.start).ne hvw) (by simp) (dst_ne_y _ _ _) (dst_ne_y _ _ _)
      ?_ (fun h => middle_old h) ?_
    · rintro a b ha hb nav naw nbv nbw
      obtain ⟨i,hi,rfl⟩ := neighbor ha
      obtain ⟨j,hj,rfl⟩ := neighbor hb
      have ei := (hall i hi).resolve_right (fun h => h.elim
        (fun e => nav (congrArg _ e)) (fun e => naw (congrArg _ e)))
      have ej := (hall j hj).resolve_right (fun h => h.elim
        (fun e => nbv (congrArg _ e)) (fun e => nbw (congrArg _ e)))
      rw [ei,ej]
    · intro b h
      rcases h.2 with (⟨_,he,_⟩|⟨i,j,he,eq,rfl⟩) | (⟨_,eq,_⟩|⟨i,j,_,_,eq⟩)
      · cases he
      · obtain ⟨rfl,hd⟩ := src_eq_y.mp eq.symm
        rcases hall j he.2 with rfl|rfl|rfl
        · exact (hu hd).elim
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
      · exact .inl eq
      · exact (dst_ne_y _ _ _ eq.symm).elim
  · apply Geo.mono hp
    intro a b h
    have old : ∀ a b, (f : (middle G).Adj a b) → a ≠ .y := by
      rintro a b ⟨_,(⟨hf',_⟩|⟨u,v,_,rfl,rfl⟩) | (⟨hf',_⟩|⟨u,v,_,rfl,rfl⟩)⟩
      · exact (hf hf').elim
      · exact fun eq => hf (src_eq_y.mp eq).2.1
      · exact (hf hf').elim
      · exact dst_ne_y _ _ _
    exact middle_old h (old a b h) (old b a h.symm)

private def third (G : Input) : SimpleGraph (Label G) := SimpleGraph.fromRel fun a b =>
  (fork G ∧ ((a = .old G.start ∧ b = .x) ∨ (a = .x ∧ b = .y))) ∨
    ∃ u v, retained G u v ∧ a = src G u v ∧ b = dest G u v

private theorem third_old (h : (third G).Adj a b) (ha : a ≠ .x) (hb : b ≠ .x) :
    (middle G).Adj a b := by
  refine ⟨h.1,?_⟩
  rcases h.2 with (⟨_,⟨_,rfl⟩|⟨rfl,_⟩⟩|he) | (⟨_,⟨_,rfl⟩|⟨rfl,_⟩⟩|he)
  · exact (hb rfl).elim
  · exact (ha rfl).elim
  · exact .inl (.inr he)
  · exact (ha rfl).elim
  · exact (hb rfl).elim
  · exact .inr (.inr he)

private theorem third_x (h : (third G).Adj .x b) :
    fork G ∧ (b = .old G.start ∨ b = .y) := by
  rcases h.2 with (⟨hf,⟨he,_⟩|⟨_,he⟩⟩|⟨u,v,_,he,_⟩) | (⟨hf,⟨he,_⟩|⟨_,he⟩⟩|⟨u,v,_,_,he⟩)
  · cases he
  · exact ⟨hf,.inr he⟩
  · unfold src at he; split at he <;> cases he
  · exact ⟨hf,.inl he⟩
  · cases he
  · exact (dst_ne_x _ _ _ he.symm).elim

private theorem third_planar (hG : OriginalClass G) : IsPlanar (third G) := by
  have hp := middle_planar hG
  by_cases hf : fork G
  · have had : (middle G).Adj (.old G.start) .y :=
      ⟨by simp,.inl (.inl ⟨hf,rfl,rfl⟩)⟩
    refine Geo.subdivide (y := .x) hp had (by simp) (by simp)
      (fun h => third_old h) (fun h => (third_x h).2) ?_
    rintro ⟨_,(⟨_,⟨_,h⟩|⟨h,_⟩⟩|⟨u,v,_,_,h⟩) | (⟨_,⟨h,_⟩|⟨h,_⟩⟩|⟨u,v,he,_,h⟩)⟩
    · cases h
    · cases h
    · exact dst_ne_y _ _ _ h.symm
    · cases h
    · cases h
    · exact dst_ne_root he h.symm
  · apply Geo.mono hp
    intro a b h
    exact third_old h (fun eq => hf (third_x (eq ▸ h)).1)
      (fun eq => hf (third_x (eq ▸ h.symm)).1)

private theorem all_planar (hG : OriginalClass G) :
    IsPlanar (SimpleGraph.fromRel (edge G)) := by
  refine Geo.pendant (x := .old G.start) (y := .start) (third_planar hG) (by simp) ?_ ?_
  · rintro a b ⟨hne,he|he⟩ ha hb
    · exact ⟨hne,.inl (he.resolve_left (fun h => ha h.1))⟩
    · exact ⟨hne,.inr (he.resolve_left (fun h => hb h.1))⟩
  · rintro b ⟨_,he|he⟩
    · exact edge_from_s.mp he
    · rcases he with ⟨_,h⟩|⟨_,⟨_,h⟩|⟨_,h⟩⟩|⟨u,v,_,_,h⟩
      · cases h
      · cases h
      · cases h
      · unfold dest at h
        split at h <;> cases h

theorem planar {H : Input} (hG : OriginalClass G) (C : Coding G H) :
    IsPlanar (underlying H) := by
  refine Geo.pull (all_planar hG) C.name C.inj ?_
  rintro a b ⟨hne,he|he⟩
  · exact ⟨C.inj.ne hne,.inl ((C.arc _ _).mp he)⟩
  · exact ⟨C.inj.ne hne,.inr ((C.arc _ _).mp he)⟩

end Plane
end Lax366914Proofs.OneExit
