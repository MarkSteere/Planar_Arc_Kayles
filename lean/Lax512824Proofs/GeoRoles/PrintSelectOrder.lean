import Lax512824Proofs.GeoRoles.Core

/-! First and consecutive entries in each increasing scan. -/
namespace Lax512824Proofs.GeoRoles.PrinterProof

theorem step_iff_split {α : Type} {xs : List α} {o t : α} :
    (o,t) ∈ steps xs ↔ ∃ p s, xs = p ++ o :: t :: s := by
  constructor
  · induction xs with
    | nil => intro h; cases h
    | cons a xs ih =>
      cases xs with
      | nil => intro h; cases h
      | cons b xs =>
        intro h
        change (o,t) ∈ (a,b) :: steps (b :: xs) at h
        rcases List.mem_cons.mp h with he | h
        · cases he
          exact ⟨[],xs,rfl⟩
        · obtain ⟨p,s,he⟩ := ih h
          exact ⟨a :: p,s,congrArg (a :: ·) he⟩
  · rintro ⟨p,s,rfl⟩
    induction p with
    | nil => exact List.mem_cons_self
    | cons a p ih => cases p <;> exact List.mem_cons_of_mem _ ih

theorem head_iff_first {xs : List Occ} {k : Occ → Nat} {o : Occ}
    (hs : xs.Pairwise (fun a b => k a < k b)) (ho : o ∈ xs) :
    (∃ ys, xs = o :: ys) ↔ ∀ u ∈ xs, ¬ k u < k o := by
  constructor
  · rintro ⟨ys,rfl⟩ u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact Nat.lt_irrefl _
    · exact Nat.not_lt_of_ge (Nat.le_of_lt ((List.pairwise_cons.mp hs).1 u hu))
  · intro h
    cases xs with
    | nil => cases ho
    | cons a ys =>
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨ys,rfl⟩
      · exact (h a List.mem_cons_self ((List.pairwise_cons.mp hs).1 o ho)).elim

theorem step_iff_between {xs : List Occ} {k : Occ → Nat} {o t : Occ}
    (hs : xs.Pairwise (fun a b => k a < k b)) (ho : o ∈ xs) (ht : t ∈ xs) :
    (o,t) ∈ steps xs ↔ k o < k t ∧ ∀ u ∈ xs, ¬ (k o < k u ∧ k u < k t) := by
  rw [step_iff_split]
  constructor
  · rintro ⟨p,s,rfl⟩
    obtain ⟨_,hs,hp⟩ := List.pairwise_append.mp hs
    obtain ⟨ho,hs⟩ := List.pairwise_cons.mp hs
    refine ⟨ho t List.mem_cons_self, ?_⟩
    intro u hu hu'
    rcases List.mem_append.mp hu with hu | hu
    · exact Nat.lt_asymm hu'.1 (hp _ hu o List.mem_cons_self)
    rcases List.mem_cons.mp hu with rfl | hu
    · exact Nat.lt_irrefl _ hu'.1
    rcases List.mem_cons.mp hu with rfl | hu
    · exact Nat.lt_irrefl _ hu'.2
    · exact Nat.lt_asymm hu'.2 ((List.pairwise_cons.mp hs).1 _ hu)
  · rintro ⟨hlt,hn⟩
    obtain ⟨p,s,rfl⟩ := List.append_of_mem ho
    obtain ⟨_,hs,hp⟩ := List.pairwise_append.mp hs
    obtain ⟨ho,hs⟩ := List.pairwise_cons.mp hs
    have hts : t ∈ s := by
      rcases List.mem_append.mp ht with ht | ht
      · exact (Nat.lt_asymm hlt (hp _ ht o List.mem_cons_self)).elim
      · exact (List.mem_cons.mp ht).resolve_left (by rintro rfl; exact Nat.lt_irrefl _ hlt)
    have hh := (head_iff_first (k := k) hs hts).mpr (fun u hu h =>
      hn u (List.mem_append_right _ (List.mem_cons_of_mem _ hu)) ⟨ho _ hu,h⟩)
    obtain ⟨ys,rfl⟩ := hh
    exact ⟨p,ys,rfl⟩

end Lax512824Proofs.GeoRoles.PrinterProof
