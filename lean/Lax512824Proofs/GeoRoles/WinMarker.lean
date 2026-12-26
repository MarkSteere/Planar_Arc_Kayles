import Lax512824Proofs.GeoRoles.WinTools
import Lax512824Proofs.GeoRoles.WinBase

/-! An occurrence belongs to exactly one branch. Starting at its marker,
the rest of that branch alternates a separating role with the marker of
the next occurrence in the same column, up to the already used merge. -/

namespace Lax512824Proofs.GeoRoles.WinnerReview
open Lax512824Proofs.GeoRoles.DrawingReview

private def pairs (xs : List Occ) : List Base :=
  xs.flatMap fun t => [.between t, .marker t]

private theorem column_split (f : Matrix) (o : Occ) (ho : o ∈ f.occurrences) :
    ∃ p : List Occ, (f.occurrences.filter fun t => t.col == o.col) =
      p ++ o :: later f o := by
  let xs := f.occurrences.filter fun t => t.col == o.col
  have hm : o ∈ xs := by simp [xs, ho]
  obtain ⟨p,ys,h⟩ := List.append_of_mem hm
  have nd : xs.Nodup := nd_filter f.occurrences_nodup
  rw [h] at nd
  have hp : o ∉ p := fun hx => (List.nodup_append.mp nd).2.2 o hx o (by simp) rfl
  refine ⟨p, ?_⟩
  change xs = p ++ o :: xs.drop (xs.idxOf o + 1)
  rw [h]
  simp [List.idxOf_append, hp, List.drop_append]

private theorem occurrence_variable (f : Matrix) (o : Occ) (ho : o ∈ f.occurrences) :
    o.col / 2 ∈ f.variables := by
  obtain ⟨j, _, hrow⟩ := List.mem_flatMap.mp ho
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hrow
  have h := List.mem_range.mp (List.mem_filter.mp hc).1
  simp [Matrix.variables]
  omega

private theorem branch_split (f : Matrix) (o : Occ) (ho : o ∈ f.occurrences) :
    ∃ pre : List Base, f.branch (o.col / 2) (o.col % 2 == 1) =
      pre ++ Base.marker o :: pairs (later f o) := by
  have hc : 2 * (o.col / 2) + (o.col % 2 == 1).toNat = o.col := by
    cases ha : o.col % 2 == 1 <;> simp at ha ⊢ <;> omega
  obtain ⟨p,h⟩ := column_split f o ho
  simp only [Matrix.branch, hc, h]
  cases p with
  | nil => exact ⟨_, rfl⟩
  | cons a p =>
    refine ⟨(if o.col / 2 % 2 == 1 then [Base.lead (o.col / 2) (o.col % 2 == 1)] else []) ++
      (Base.marker a :: (pairs p ++ [.between o])), ?_⟩
    simp [separated, pairs]

private theorem this_column {f : Matrix} {v : Nat} {sgn : Bool} {t : Occ}
    (h : Base.marker t ∈ f.branch v sgn ∨ Base.between t ∈ f.branch v sgn) :
    t.col = 2 * v + sgn.toNat := by
  let xs := f.occurrences.filter fun x => x.col == 2 * v + sgn.toNat
  have hx : t ∈ xs := by
    unfold Matrix.branch at h
    change _ ∈ _ ++ (if xs.isEmpty then _ else separated _ _ xs) ∨
      _ ∈ _ ++ (if xs.isEmpty then _ else separated _ _ xs) at h
    generalize eq : xs = ys at h ⊢
    cases ys with
    | nil => simp at h
    | cons a xs => simpa [separated] using h
  exact eq_of_beq (List.mem_filter.mp hx).2

private theorem choices_clear (f : Matrix) (j : Nat) (t : Occ) :
    Base.marker t ∉ f.choices j ∧ Base.between t ∉ f.choices j := by
  unfold Matrix.choices
  split
  · simp
  split
  · simp
  cases f.row j <;> simp [separated]

private theorem marked {f : Matrix} {a : Nat → Bool} {o t : Occ}
    (h : br (.marker t) ∈ seenAtPick f a o ∨ br (.between t) ∈ seenAtPick f a o) :
    truth a t := by
  have h' : Base.marker t ∈ assigned f a ∨ Base.between t ∈ assigned f a := by
    have hc := choices_clear f o.row t
    have h₁ (n : Nat) : Base.marker t ∉ (f.choices o.row).take n :=
      fun h => hc.1 (List.mem_of_mem_take h)
    have h₂ (n : Nat) : Base.between t ∉ (f.choices o.row).take n :=
      fun h => hc.2 (List.mem_of_mem_take h)
    simpa [seenAtPick, br, selected, h₁, h₂, -List.map_take, -List.map_append] using h
  have hx : ∃ v, t.col = 2 * v + (a v).toNat := by
    simp [assigned, bridgeList] at h'
    rcases h' with ⟨v,_,hv⟩ | ⟨v,_,hv⟩
    · exact ⟨v, this_column (.inl hv)⟩
    · exact ⟨v, this_column (.inr hv)⟩
  obtain ⟨v,hv⟩ := hx
  have hd : t.col / 2 = v := by cases he : a v <;> simp [he] at hv <;> omega
  simp only [truth, hd]
  cases he : a v <;> simp [he] at hv ⊢ <;> omega

private theorem marked_iff (f : Matrix) (a : Nat → Bool) (o : Occ) (ho : o ∈ f.occurrences) :
    br (.marker o) ∈ seenAtPick f a o ↔ truth a o := by
  refine ⟨fun h => marked (.inl h), fun ht => ?_⟩
  obtain ⟨p,hp⟩ := branch_split f o ho
  apply List.mem_map.mpr
  refine ⟨Base.marker o,List.mem_append_left _ ?_,rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨_, occurrence_variable f o ho, ?_⟩
  unfold truth at ht
  simp [ht, hp]

private theorem trail_unique (f : Matrix) (o : Occ) (ho : o ∈ f.occurrences) :
    (Base.marker o :: pairs (later f o)).Nodup := by
  obtain ⟨p, hp⟩ := column_split f o ho
  have nd : (f.occurrences.filter fun t => t.col == o.col).Nodup :=
    nd_filter f.occurrences_nodup
  rw [hp] at nd
  have full : (pairs (o :: later f o)).Nodup := by
    refine nd_flat (List.nodup_append.mp nd).2.1 (fun _ _ => by simp) ?_
    intro a _ b _ x ha hb
    simp at ha hb
    rcases ha with rfl | rfl <;> simpa using hb
  exact (List.nodup_cons.mp full).2

private theorem suffix_edges {xs : List Base} {e : Base × Base} (he : e ∈ steps xs)
    (p : List Base) : e ∈ steps (p ++ xs) := by
  induction p with
  | nil => exact he
  | cons a p ih =>
    rw [List.cons_append]
    generalize h : p ++ xs = ys at ih ⊢
    cases ys with
    | nil => simp [steps] at ih
    | cons b ys => exact .tail _ ih

private theorem trail_edges (f : Matrix) (o : Occ) (ho : o ∈ f.occurrences) :
    ∀ e ∈ steps ((Base.marker o :: pairs (later f o)) ++ [.merge (o.col / 2)]),
      e ∈ f.baseEdges := by
  intro e he
  obtain ⟨p,hp⟩ := branch_split f o ho
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,occurrence_variable f o ho,?_⟩)
  have hm : e ∈ steps ([Base.fork (o.col / 2)] ++
      f.branch (o.col / 2) (o.col % 2 == 1) ++ [.merge (o.col / 2)]) := by
    rw [hp]
    simpa only [List.append_assoc] using suffix_edges he ([Base.fork (o.col / 2)] ++ p)
  apply List.mem_append_left
  cases h : o.col % 2 == 1
  · rw [h] at hm
    exact List.mem_append_right _ hm
  · rw [h] at hm
    exact List.mem_append_left _ hm

private theorem trail_clear (f : Matrix) (a : Nat → Bool) (o : Occ)
    (ht : ¬ truth a o) (b : Base) (hb : b ∈ pairs (later f o)) :
    br b ∉ seenAtPick f a o := by
  obtain ⟨t,hm,hb⟩ := List.mem_flatMap.mp hb
  have hc : t.col = o.col := eq_of_beq (List.mem_filter.mp (List.mem_of_mem_drop hm)).2
  have hn : ¬ truth a t := by simpa only [truth, hc] using ht
  simp at hb
  intro h
  apply hn
  rcases hb with rfl | rfl
  · exact marked (.inr h)
  · exact marked (.inl h)

private theorem forced_to_merge (f : Matrix) (x z : Base) (xs : List Base) (s : List Role)
    (kind : ∀ b ∈ x :: xs, ∃ t, b = Base.marker t ∨ b = Base.between t)
    (edges : ∀ e ∈ steps ((x :: xs) ++ [z]), e ∈ f.baseEdges)
    (nd : (x :: xs).Nodup) (clear : ∀ b ∈ xs, br b ∉ s) (merge : br z ∈ s) :
    forced f.diagram (br x) (br x :: s) (xs.map br) := by
  induction xs generalizing x s <;>
    have out (y : Base) (ha : (x,y) ∈ f.baseEdges) (r : Role) :
      (br x,r) ∈ f.diagram.arcs ↔ r = br y := by
      obtain ⟨t,h⟩ := kind x (.head _)
      rcases h with rfl | rfl <;>
        exact base_arc_unique f (by simp) (by simp) (by simp) ha r
  case nil =>
    intro y hy
    have h := (out z (edges _ (.head _)) y).mp hy.1
    exact hy.2 (h.symm ▸ List.mem_cons_of_mem _ merge)
  case cons y ys ih =>
    have hxy := edges (x,y) (.head _)
    obtain ⟨hx,nd'⟩ := List.nodup_cons.mp nd
    have fresh (b : Base) (hb : b ∈ y :: ys) : br b ∉ br x :: s := by
      have ne : b ≠ x := fun e => hx (e ▸ hb)
      simp [br, ne, clear b hb]
    constructor
    · intro r
      rw [legal, out y hxy]
      exact ⟨And.left, fun h => ⟨h, h.symm ▸ fresh y (.head _)⟩⟩
    · apply ih y (br x :: s) (fun b hb => kind b (.tail _ hb))
        (fun e he => edges e (.tail _ he)) nd'
        (fun b hb => fresh b (.tail _ hb)) (.tail _ merge)

/-- A true literal is blocked. A false literal has exactly two forced steps
for each later occurrence of its column, followed by a blocked merge. -/
theorem lemma2 : ∀ (f : Matrix) (a : Nat → Bool), ∀ o ∈ f.occurrences,
  (br (.marker o) ∈ seenAtPick f a o ↔ truth a o) ∧
  (¬ truth a o → ∀ s : List Role,
    (∀ b, br b ∈ s ↔ br b ∈ seenAtPick f a o) →
    (suffix f o).length = 2 * (later f o).length ∧
    forced f.diagram (br (.marker o)) (br (.marker o) :: s) (suffix f o)) := by
  intro f a o ho
  refine ⟨marked_iff f a o ho, ?_⟩
  intro ht s hs
  constructor
  · unfold suffix
    induction later f o with
    | nil => rfl
    | cons t xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  · have eq : suffix f o = (pairs (later f o)).map br := by
      unfold suffix pairs
      induction later f o with
      | nil => rfl
      | cons t xs ih => simp only [List.flatMap_cons, List.map_append, ih]; rfl
    rw [eq]
    refine forced_to_merge f _ _ _ _ ?_ (trail_edges f o ho) (trail_unique f o ho)
      (fun b hb h => trail_clear f a o ht b hb ((hs b).mp h)) ?_
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact ⟨o, Or.inl rfl⟩
      obtain ⟨t,_,h⟩ := List.mem_flatMap.mp h
      exact ⟨t, by simpa [or_comm] using h⟩
    · apply (hs _).mpr
      refine List.mem_map.mpr ⟨_, List.mem_append_left _ ?_,rfl⟩
      exact List.mem_flatMap.mpr ⟨_, occurrence_variable f o ho, by simp⟩

end Lax512824Proofs.GeoRoles.WinnerReview
