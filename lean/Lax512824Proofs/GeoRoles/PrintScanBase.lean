import Lax512824Proofs.GeoRoles.PrintScan

/-!
In either kind of scan the delay belongs to every selected entry after
the first one. A reverse scan visits the delay after its own square.
-/

namespace Lax512824Proofs.GeoRoles.PrinterProof
open Lax512824Proofs.GeoRoles.Printer

private theorem scanned_block (n : Nat) (p : Nat → Bool) (a : Nat → Occ)
    (sq delay : Occ → Base) (earlier : Occ → Bool) (fallback : Base)
    (he : ∀ i, earlier (a i) = ((List.range n).any fun k => decide (k < i) && p k)) :
    let xs := ((List.range n).filter p).map a
    (if (List.range n).any p then
       xs.flatMap (fun x => (if earlier x then [delay x] else []) ++ [sq x])
     else [fallback]) =
      if xs.isEmpty then [fallback] else separated sq delay xs := by
  dsimp only
  have ha : (List.range n).any p = false ↔ (List.range n).filter p = [] := by
    rw [List.any_eq_false, List.filter_eq_nil_iff]
  cases hl : (List.range n).filter p with
  | nil => simp [ha.mpr hl]
  | cons b bs =>
    have hsome : (List.range n).any p = true := by
      cases hb : (List.range n).any p with
      | true => rfl
      | false => rw [ha.mp hb] at hl; contradiction
    have hlt : ∀ j ∈ bs, b < j := by
      have h := (List.pairwise_lt_range (n := n)).filter p
      rw [hl, List.pairwise_cons] at h
      exact h.1
    have first : earlier (a b) = false := by
      rw [he, List.any_eq_false]
      intro j hj hjp
      obtain ⟨hjb, hp⟩ := Bool.and_eq_true_iff.mp hjp
      have hmem := List.mem_filter.mpr ⟨hj, hp⟩
      rw [hl, List.mem_cons] at hmem
      have hsmall := of_decide_eq_true hjb
      rcases hmem with rfl | h
      · omega
      · have := hlt j h
        omega
    have more : ∀ x ∈ bs.map a, earlier x = true := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      have hb : b ∈ (List.range n).filter p := by simp [hl]
      obtain ⟨hr,hp⟩ := List.mem_filter.mp hb
      rw [he, List.any_eq_true]
      exact ⟨b, hr, Bool.and_eq_true_iff.mpr ⟨decide_eq_true (hlt j hj), hp⟩⟩
    simp only [hsome, ↓reduceIte, List.map_cons, List.isEmpty_cons, Bool.false_eq_true,
      List.flatMap_cons, first, separated, List.nil_append, List.cons_append, List.cons.injEq,
      true_and]
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro x hx
    simp [more x hx]

theorem choices_eq (f : Matrix) (j : Nat) (hn : 0 < f.count) :
    Printer.choices f j = f.choices j := by
  unfold Printer.choices Matrix.choices
  rw [cols_eq, if_neg (show ¬(f.count == 0) = true by simp [Nat.ne_of_gt hn])]
  exact scanned_block (4 * f.rounds) (hit f j) (fun c => ⟨j,c⟩)
    .pick .skipLiteral (earlierCol f) (.empty j) (fun _ => rfl)

theorem side_eq (f : Matrix) (v : Nat) (p : Bool) (hv : v < 2 * f.rounds) :
    side f v p false = f.branch v p := by
  have ep : 2 * v + p.toNat = column v p := by cases p <;> rfl
  have hc : column v p < 4 * f.rounds := by unfold column; split <;> omega
  simp only [side, Matrix.branch, ep, ← column_eq f _ hc, rows_eq,
    Bool.false_eq_true, ↓reduceIte]
  apply congrArg (List.append _)
  exact scanned_block f.count (fun j => hit f j (column v p)) (fun j => ⟨j,column v p⟩)
    .marker .between (earlierRow f) (.spare v p) (fun _ => rfl)

theorem side_rev (f : Matrix) (v : Nat) (p : Bool) :
    side f v p true = (side f v p false).reverse := by
  simp only [side, rows_rev, Bool.false_eq_true, ↓reduceIte, List.reverse_append]
  split
  · rw [List.reverse_flatMap]
    congr 2
    funext o
    cases h : earlierRow f o <;> simp [h]
    split <;> rfl
  · simp; split <;> rfl

private theorem selectors_eq (f : Matrix) :
    (if f.count == 0 then [Base.clause 0] else
       scan f.count false fun j => [Base.clause j] ++ Printer.choices f j ++
         (if j + 1 < f.count then [Base.skipClause j] else [])) =
       f.selectors.flatMap f.block := by
  by_cases hz : f.count = 0
  · simp [Matrix.selectors, Matrix.block, Matrix.choices, hz]
  · have hp : 0 < f.count := Nat.pos_of_ne_zero hz
    simp only [beq_iff_eq, hz, ↓reduceIte, scan, Matrix.selectors,
      Nat.max_eq_right hp, choices_eq f _ hp, Bool.false_eq_true]
    rfl

theorem base_eq (f : Matrix) : Printer.base f = f.order := by
  unfold Printer.base Matrix.order
  dsimp only
  rw [selectors_eq, scan_rev, List.reverse_flatMap]
  unfold Matrix.variables
  congr 1
  · apply congrArg (fun xs => xs ++ f.selectors.flatMap f.block)
    unfold scan
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro v hv
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [side_eq f v true (List.mem_range.mp hv)]
    rfl
  · rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro v hv
    rw [List.mem_reverse] at hv
    rw [side_rev, side_eq f v false (List.mem_range.mp hv)]
    rfl

end Lax512824Proofs.GeoRoles.PrinterProof
