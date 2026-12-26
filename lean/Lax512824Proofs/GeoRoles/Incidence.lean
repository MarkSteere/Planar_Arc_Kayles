import Lax512824Proofs.GeoRoles.UniqueLists

/-! Count both ends of each arc. Counting items of the list is an upper
bound even before passing to the arc relation, which ignores duplicates. -/
namespace Lax512824Proofs.GeoRoles

def incidence {α : Type} [DecidableEq α] (x : α) (es : List (α × α)) : Nat :=
  (es.map Prod.fst).count x + (es.map Prod.snd).count x

theorem incidence_append {α : Type} [DecidableEq α] (x : α)
    (es fs : List (α × α)) :
    incidence x (es ++ fs) = incidence x es + incidence x fs := by
  simp only [incidence, List.map_append, List.count_append]
  omega

theorem count_once {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (h : xs.Nodup) (x : α) : xs.count x ≤ 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hxs⟩ := List.nodup_cons.mp h
    by_cases he : a = x
    · subst a
      simp [List.count_eq_zero_of_not_mem ha]
    · simpa [List.count_cons, he] using ih hxs

end Lax512824Proofs.GeoRoles
