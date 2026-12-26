import Lax512824Proofs.GeoRoles.UniqueLists

/-!
Every base vertex belongs to one variable column or one clause row.
The fork, merge and bridge go with the positive column. This assignment
distinguishes the blocks of the base order even when a row is repeated.
-/
namespace Lax512824Proofs.GeoRoles

private def owner : Base → Nat ⊕ Nat
  | .fork v | .merge v | .bridge v => .inl (2*v + 1)
  | .lead v s | .spare v s => .inl (2*v + s.toNat)
  | .marker o | .between o => .inl o.col
  | .clause j | .skipClause j | .empty j => .inr j
  | .pick o | .skipLiteral o => .inr o.row
  | .badStart | .badEnd => .inr 0

private theorem sep_cases {s d : Occ → Base} {xs : List Occ} {b : Base}
    (h : b ∈ separated s d xs) :
    ∃ a ∈ xs, b = s a ∨ b = d a := by
  cases xs with
  | nil => simp [separated] at h
  | cons a xs =>
    simp [separated] at h
    rcases h with rfl | ⟨y, hy, e⟩
    · exact ⟨a, by simp, Or.inl rfl⟩
    · exact ⟨y, by simp [hy], e.symm⟩

/-- Add the first missing delay temporarily, so that every occurrence
contributes one pair. Dropping the first delay preserves uniqueness. -/
private theorem sep_unique {xs : List Occ} (h : xs.Nodup) {s d : Occ → Base}
    (hs : Function.Injective s) (hd : Function.Injective d)
    (hne : ∀ a b, d a ≠ s b) : (separated s d xs).Nodup := by
  have full : (xs.flatMap fun a => [d a, s a]).Nodup := by
    refine nd_flat h (fun a _ => by simp [hne]) ?_
    intro a _ b _ x ha hb
    simp at ha hb
    rcases ha with rfl | rfl
    · exact hb.elim (fun e => hd e) (fun e => (hne _ _ e).elim)
    · exact hb.elim (fun e => (hne _ _ e.symm).elim) (fun e => hs e)
  cases xs with
  | nil => exact List.nodup_nil
  | cons a xs => exact (List.nodup_cons.mp full).2

private theorem branch_owner {f : Matrix} {v : Nat} {s : Bool} {b : Base}
    (h : b ∈ f.branch v s) :
    owner b = .inl (2*v + s.toNat) ∧
    b ≠ .fork v ∧ b ≠ .merge v ∧ b ≠ .bridge v := by
  simp [Matrix.branch] at h
  rcases h with ⟨_, rfl⟩ | h
  · simp [owner]
  split at h
  · obtain rfl := List.mem_singleton.mp h
    simp [owner]
  · obtain ⟨o, ho, h⟩ := sep_cases h
    have hc := eq_of_beq (List.mem_filter.mp ho).2
    rcases h with rfl | rfl <;> simp [owner, hc]

private theorem branch_unique (f : Matrix) (v : Nat) (s : Bool) :
    (f.branch v s).Nodup := by
  refine nd_append ?_ ?_ ?_
  · split <;> simp
  · split
    · simp
    · exact sep_unique (List.filter_sublist.nodup f.occurrences_nodup)
        (fun _ _ e => Base.marker.inj e) (fun _ _ e => Base.between.inj e) (by simp)
  · intro a ha hb
    split at ha <;> simp at ha
    subst a
    split at hb
    · simp at hb
    · obtain ⟨_, _, e⟩ := sep_cases hb
      simp at e

private def front (f : Matrix) (v : Nat) : List Base :=
  [.fork v] ++ f.branch v true ++ [.merge v] ++ bridgeList v

private theorem front_owner {f : Matrix} {v : Nat} {b : Base} (h : b ∈ front f v) :
    owner b = .inl (2*v + 1) := by
  simp [front, bridgeList] at h
  rcases h with rfl | h | rfl | ⟨_, rfl⟩
  · rfl
  · exact (branch_owner h).1
  · rfl
  · rfl

private theorem front_unique (f : Matrix) (v : Nat) : (front f v).Nodup := by
  simp [front, List.nodup_append, bridgeList]
  exact ⟨fun h => (branch_owner h).2.1 rfl, branch_unique f v true,
    by split <;> simp, fun _ h => ⟨(branch_owner h).2.2.1, fun _ => (branch_owner h).2.2.2⟩⟩

private theorem choice_owner {f : Matrix} {j : Nat} {b : Base} (h : b ∈ f.choices j) :
    owner b = .inr j ∧ b ≠ .clause j ∧ b ≠ .skipClause j := by
  simp [Matrix.choices] at h
  obtain ⟨_, h⟩ := h
  split at h
  · obtain rfl := List.mem_singleton.mp h
    simp [owner]
  · obtain ⟨o, ho, h⟩ := sep_cases h
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ho
    rcases h with rfl | rfl <;> simp [owner]

private theorem block_owner {f : Matrix} {j : Nat} {b : Base} (h : b ∈ f.block j) :
    owner b = .inr j := by
  simp [Matrix.block] at h
  rcases h with rfl | h | ⟨_, rfl⟩
  · rfl
  · exact (choice_owner h).1
  · rfl

private theorem block_unique (f : Matrix) (j : Nat) : (f.block j).Nodup := by
  have hc : (f.choices j).Nodup := by
    unfold Matrix.choices
    split
    · simp
    split
    · simp
    · exact sep_unique (f.row_nodup j)
        (fun _ _ e => Base.pick.inj e) (fun _ _ e => Base.skipLiteral.inj e) (by simp)
  simp [Matrix.block, List.nodup_append]
  exact ⟨fun h => (choice_owner h).2.1 rfl, hc,
    by split <;> simp, fun _ h _ => (choice_owner h).2.2⟩

theorem Matrix.order_nodup (f : Matrix) : f.order.Nodup := by
  have pos : (f.variables.flatMap (front f)).Nodup := by
    refine nd_flat List.nodup_range (fun v _ => front_unique f v) ?_
    intro v _ u _ x ha hb
    have e := Sum.inl.inj ((front_owner ha).symm.trans (front_owner hb))
    omega
  have rows : (f.selectors.flatMap f.block).Nodup := by
    refine nd_flat List.nodup_range (fun j _ => block_unique f j) ?_
    intro j _ k _ x ha hb
    exact Sum.inr.inj ((block_owner ha).symm.trans (block_owner hb))
  have neg : (f.variables.flatMap (fun v => f.branch v false)).Nodup := by
    refine nd_flat List.nodup_range (fun v _ => branch_unique f v false) ?_
    intro v _ u _ x ha hb
    have e := Sum.inl.inj ((branch_owner ha).1.symm.trans (branch_owner hb).1)
    omega
  refine nd_append (nd_append pos rows ?_)
    (List.pairwise_reverse.mpr (neg.imp fun h => Ne.symm h)) ?_
  · intro x hp hr
    obtain ⟨_, _, ha⟩ := List.mem_flatMap.mp hp
    obtain ⟨_, _, hb⟩ := List.mem_flatMap.mp hr
    exact Sum.inl_ne_inr ((front_owner ha).symm.trans (block_owner hb))
  · intro x hx hn
    obtain ⟨_, _, hb⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hn)
    rcases List.mem_append.mp hx with hp | hr
    · obtain ⟨_, _, ha⟩ := List.mem_flatMap.mp hp
      have e := Sum.inl.inj ((front_owner ha).symm.trans (branch_owner hb).1)
      simp only [Bool.toNat_false] at e
      omega
    · obtain ⟨_, _, ha⟩ := List.mem_flatMap.mp hr
      exact Sum.inl_ne_inr ((branch_owner hb).1.symm.trans (block_owner ha))

end Lax512824Proofs.GeoRoles
