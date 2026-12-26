import Lax512824Proofs.GeoRoles.Core

/-!
Each variable branch and each literal selector alternates squares and
circles. The even variable of a round is always followed by its odd
partner. Only an odd variable can lead to the clause selectors.
-/

namespace Lax512824Proofs.GeoRoles

private def Alternates (xs : List Base) : Prop :=
  ∀ e ∈ steps xs, e.1.square ≠ e.2.square

private theorem alternates_cons (a b : Base) (xs : List Base) :
    Alternates (a :: b :: xs) ↔ a.square ≠ b.square ∧ Alternates (b :: xs) := by
  simp [Alternates, steps]

private theorem alternates_one (a : Base) : Alternates [a] := by
  simp [Alternates, steps]

/-- A sequence of squares with one circle inserted between each two.
The left end is a circle. The right end can stop or append a circle. -/
private theorem alternates_run (sq delay : Occ → Base)
    (hs : ∀ o, (sq o).square = true) (hd : ∀ o, (delay o).square = false)
    (a : Base) (ha : a.square = false) (o : Occ) (rest : List Occ)
    (tail : List Base) (ht : ∀ b : Base, b.square = true → Alternates (b :: tail)) :
    Alternates (a :: (separated sq delay (o :: rest) ++ tail)) := by
  induction rest generalizing a o with
  | nil =>
    simp only [separated, List.flatMap_nil, List.cons_append, List.nil_append]
    exact (alternates_cons ..).mpr ⟨by simp [ha, hs], ht _ (hs o)⟩
  | cons p more ih =>
    simp only [separated, List.flatMap_cons, List.cons_append, List.nil_append]
    apply (alternates_cons ..).mpr
    refine ⟨by simp [ha, hs], ?_⟩
    apply (alternates_cons ..).mpr
    exact ⟨by simp [hs, hd], ih _ (hd p) p⟩

private theorem branch_colors (f : Matrix) (v : Nat) (s : Bool) :
    Alternates ([Base.fork v] ++ f.branch v s ++ [.merge v]) := by
  have run (a : Base) (ha : a.square = false) (xs : List Occ) :
      Alternates (a :: ((if xs.isEmpty then [Base.spare v s]
                         else separated .marker .between xs) ++ [.merge v])) := by
    cases xs with
    | nil => simp [alternates_cons, alternates_one, Base.square]
             exact ha
    | cons o rest =>
      apply alternates_run .marker .between (fun _ => rfl) (fun _ => rfl) a ha o rest
      intro b hb
      simp [alternates_cons, alternates_one, Base.square]
      exact hb
  by_cases hv : v % 2 == 1
  · simp only [Matrix.branch, if_pos hv, List.cons_append, List.nil_append, alternates_cons]
    exact ⟨by simp [Base.square, hv], run _ rfl _⟩
  · simp only [Matrix.branch, if_neg hv, List.cons_append, List.nil_append]
    exact run _ (by simp [Base.square, hv]) _

private theorem following_colors (f : Matrix) (v : Nat) (hv : v ∈ f.variables) :
    Alternates ([Base.merge v] ++ bridgeList v ++ [f.following v]) := by
  have bound : v < 2 * f.rounds := List.mem_range.mp hv
  by_cases odd : v % 2 = 1
  · have even : (v + 1) % 2 ≠ 1 := by omega
    unfold Matrix.following
    split <;> simp [bridgeList, odd, alternates_cons, alternates_one, Base.square, even]
  · have next : v + 1 < 2 * f.rounds := by omega
    have partner : (v + 1) % 2 = 1 := by omega
    simp [bridgeList, odd, Matrix.following, next, alternates_cons, alternates_one,
      Base.square, partner]

private theorem choices_colors (f : Matrix) (j : Nat) :
    Alternates (.clause j :: f.choices j) := by
  unfold Matrix.choices
  split
  · exact alternates_one _
  · cases f.row j with
    | nil => simp [alternates_cons, alternates_one, Base.square]
    | cons o rest =>
      simpa using alternates_run .pick .skipLiteral (fun _ => rfl) (fun _ => rfl)
        (.clause j) rfl o rest [] (fun _ _ => alternates_one _)

theorem base_colors (f : Matrix) (e : Base × Base) (he : e ∈ f.baseEdges) :
    e.1.square ≠ e.2.square := by
  rcases List.mem_append.mp he with hr | hc
  · obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp hr
    simp only [Matrix.ringEdges, List.mem_append, or_assoc] at h
    rcases h with ht | hf | hn
    · exact branch_colors f v true e ht
    · exact branch_colors f v false e hf
    · exact following_colors f v hv e hn
  · obtain ⟨j, _, h⟩ := List.mem_flatMap.mp hc
    rcases List.mem_append.mp h with hchoice | hskip
    · exact choices_colors f j e hchoice
    · have h : Alternates [.clause j, .skipClause j, .clause (j+1)] := by
        simp [alternates_cons, alternates_one, Base.square]
      split at hskip
      · exact h e hskip
      · simp at hskip

end Lax512824Proofs.GeoRoles
