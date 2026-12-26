import Lax512824Proofs.GeoRoles.Graph

/-!
A list indexed by distinct labels has no repeated element when each
block has no repetitions and an element determines its block label.
-/
namespace Lax512824Proofs.GeoRoles

theorem nd_append {α : Type} {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (sep : ∀ x ∈ xs, x ∈ ys → False) : (xs ++ ys).Nodup := by
  refine List.nodup_append.mpr ⟨hx, hy, ?_⟩
  rintro x h y k rfl
  exact sep x h k

theorem nd_flat {α β : Type} {xs : List α} {f : α → List β}
    (hx : xs.Nodup) (hl : ∀ a ∈ xs, (f a).Nodup)
    (sep : ∀ a ∈ xs, ∀ b ∈ xs, ∀ x ∈ f a, x ∈ f b → a = b) :
    (xs.flatMap f).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨hl, List.Pairwise.imp_of_mem ?_ hx⟩
  rintro a b ha hb hab x h y k rfl
  exact hab (sep a ha b hb x h k)

theorem nd_map {α β : Type} {xs : List α} {f : α → β} (hx : xs.Nodup)
    (inj : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup := by
  exact List.pairwise_map.mpr (List.Pairwise.imp (fun h eq => h (inj _ _ eq)) hx)

theorem nd_filter {α : Type} {xs : List α} {p : α → Bool} (hx : xs.Nodup) :
    (xs.filter p).Nodup :=
  List.Pairwise.filter p hx

theorem Matrix.row_nodup (f : Matrix) (j : Nat) : (f.row j).Nodup := by
  exact nd_map (nd_filter List.nodup_range) (fun _ _ eq => congrArg Occ.col eq)

theorem Matrix.occurrences_nodup (f : Matrix) : f.occurrences.Nodup := by
  refine nd_flat List.nodup_range (fun j _ => f.row_nodup j) ?_
  intro j _ k _ o h k'
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  obtain ⟨_, _, eq⟩ := List.mem_map.mp k'
  exact congrArg Occ.row eq.symm

end Lax512824Proofs.GeoRoles
