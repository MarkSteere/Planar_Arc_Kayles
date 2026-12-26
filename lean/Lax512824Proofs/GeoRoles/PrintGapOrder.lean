import Lax512824Proofs.GeoRoles.PrinterRoutes

/-!
On a sorted leg the first visitor has no predecessor. Each later visitor is
the unique next one after the preceding visitor. Removing the first visitor
therefore removes just the first gap and moves the source to its exit port.
-/
namespace Lax512824Proofs.GeoRoles.PrinterProof

section
variable {α : Type} (lt : α → α → Bool) (p : α → Passage)

private def initial (src : Site) (xs : List α) : List (Site × Site) :=
  xs.flatMap fun t =>
    if xs.any (fun u => lt u t) then [] else [(src,(p t).1)]

private def depart (dst : Site) (xs : List α) (t : α) : List (Site × Site) :=
  if xs.any (lt t) then
    xs.flatMap fun u =>
      if lt t u && !(xs.any fun z => lt t z && lt z u)
      then [((p t).2,(p u).1)] else []
  else [((p t).2,dst)]

private theorem initial_head (src : Site) (x : α) (xs : List α)
    (first : ∀ t ∈ xs, lt x t = true) (none : ∀ u ∈ x :: xs, lt u x = false) :
    initial lt p src (x :: xs) = [(src,(p x).1)] := by
  have h : (x :: xs).any (fun u => lt u x) = false := by
    exact List.any_eq_false.mpr fun u hu => Bool.eq_false_iff.mp (none u hu)
  unfold initial
  rw [List.flatMap_cons, h, if_neg (by decide : false ≠ true)]
  suffices ∀ t ∈ xs, (x :: xs).any (fun u => lt u t) = true by
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and, List.flatMap_eq_nil_iff]
    exact fun t ht => if_pos (this t ht)
  intro t ht
  simp [first t ht]

private theorem depart_drop (dst : Site) (x : α) (xs : List α) (t : α)
    (h : lt t x = false) :
    depart lt p dst (x :: xs) t = depart lt p dst xs t := by
  simp [depart, h]

private theorem depart_head (dst : Site) (x : α) (xs : List α)
    (first : ∀ t ∈ xs, lt x t = true) (h : xs.any (fun _ => true) = true) :
    depart lt p dst xs x = initial lt p (p x).2 xs := by
  obtain ⟨t, ht, _⟩ := List.any_eq_true.mp h
  have next : xs.any (lt x) = true := List.any_eq_true.mpr ⟨t,ht,first t ht⟩
  unfold depart initial
  rw [if_pos next, List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro u hu
  have between : (xs.any fun z => lt x z && lt z u) = (xs.any fun z => lt z u) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨z,hz,he⟩
      exact ⟨z,hz,(Bool.and_eq_true_iff.mp he).2⟩
    · rintro ⟨z,hz,he⟩
      exact ⟨z,hz,Bool.and_eq_true_iff.mpr ⟨first z hz,he⟩⟩
  rw [first u hu, between]
  cases xs.any (fun z => lt z u) <;> rfl

theorem gap_scan (src dst : Site) (xs : List α)
    (sorted : xs.Pairwise (fun t u => lt t u = true))
    (asymm : ∀ t ∈ xs, ∀ u ∈ xs, lt t u = true → lt u t ≠ true) :
    (if xs.any (fun _ => true) then initial lt p src xs ++ xs.flatMap (depart lt p dst xs)
      else [(src,dst)]) =
    (steps ([(src,src)] ++ xs.map p ++ [(dst,dst)])).map fun e => (e.1.2,e.2.1) := by
  induction xs generalizing src with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    have none : ∀ t ∈ x :: xs, lt t x = false := by
      intro t ht
      apply Bool.eq_false_iff.mpr
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact fun h => asymm _ ht _ ht h h
      · exact asymm x List.mem_cons_self t ht (first t ht')
    have drop :
        (x :: xs).flatMap (depart lt p dst (x :: xs)) =
        (x :: xs).flatMap (depart lt p dst xs) := by
      rw [List.flatMap_def, List.flatMap_def]
      exact congrArg List.flatten (List.map_congr_left
        fun t ht => depart_drop lt p dst x xs t (none t ht))
    have recstep := ih (p x).2 tail (fun t ht u hu =>
      asymm t (List.mem_cons_of_mem _ ht) u (List.mem_cons_of_mem _ hu))
    rw [if_pos (by rfl), initial_head lt p src x xs first none, drop, List.flatMap_cons]
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [depart_head lt p dst x (y :: ys) first rfl]
      rw [if_pos (by rfl)] at recstep
      rw [recstep]
      rfl

end
end Lax512824Proofs.GeoRoles.PrinterProof
