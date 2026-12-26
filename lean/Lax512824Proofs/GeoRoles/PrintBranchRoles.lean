import Lax512824Proofs.GeoRoles.PrintSpec
import Lax512824Proofs.GeoRoles.PrintScan
import Lax512824Proofs.GeoRoles.WinRowTools

/-! Recover the bounds and the branch-specific information certified by a
listed role. A spare certifies an empty column. Each delay before a marker
already certifies its own successor. -/
namespace Lax512824Proofs.GeoRoles.PrinterProof
open Lax512824Proofs.GeoRoles.Printer Lax512824Proofs.GeoRoles.WinnerReview

theorem side_step {f : Matrix} {v : Nat} (hv : v ∈ f.variables)
    (p : Bool) {e : Base × Base}
    (h : e ∈ steps ([Base.fork v] ++ f.branch v p ++ [.merge v])) :
    e ∈ f.baseEdges := by
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨v,hv,List.mem_append_left _ ?_⟩
  cases p
  · exact List.mem_append_right _ h
  · exact List.mem_append_left _ h

theorem side_col (v : Nat) (p : Bool) : column v p = 2*v + p.toNat := by
  cases p <;> rfl

theorem side_bound {f : Matrix} {v : Nat} (hv : v ∈ f.variables) (p : Bool) :
    column v p < 4*f.rounds := by
  simp [Matrix.variables] at hv
  cases p <;> simp [column] <;> omega

def squares (v : Nat) (p : Bool) (xs : List Occ) : List Base :=
  if xs.isEmpty then [.spare v p] else separated .marker .between xs

theorem branch_rows {f : Matrix} {v : Nat} (hv : v ∈ f.variables) (p : Bool) :
    f.branch v p = (if v % 2 == 1 then [Base.lead v p] else []) ++
      squares v p (rows f false (column v p)) := by
  rw [column_eq _ _ (side_bound hv p), side_col]
  rfl

def branchInfo (f : Matrix) : Base → Prop
  | .fork v | .merge v => v ∈ f.variables
  | .bridge v | .lead v _ => v ∈ f.variables ∧ v % 2 = 1
  | .spare v p => v ∈ f.variables ∧ rows f false (column v p) = []
  | .marker o => o ∈ f.occurrences
  | .between o => o ∈ f.occurrences ∧ (Base.between o, .marker o) ∈ f.baseEdges
  | _ => True

private theorem inside_info {f : Matrix} {v : Nat} (hv : v ∈ f.variables)
    (p : Bool) {x : Base} (h : x ∈ f.branch v p) : branchInfo f x := by
  have he := branch_rows hv p
  rw [he] at h
  rcases List.mem_append.mp h with h | h
  · split at h
    · rename_i hp
      obtain rfl := List.mem_singleton.mp h
      exact ⟨hv,eq_of_beq hp⟩
    · contradiction
  generalize hs : rows f false (column v p) = l at h he
  have hm {o : Occ} (ho : o ∈ l) : o ∈ f.occurrences := by
    rw [← hs, column_eq f _ (side_bound hv p)] at ho
    exact (List.mem_filter.mp ho).1
  cases l with
  | nil =>
    obtain rfl := List.mem_singleton.mp h
    exact ⟨hv,hs⟩
  | cons a xs =>
    change x ∈ Base.marker a :: xs.flatMap (fun t => [Base.between t, Base.marker t]) at h
    rcases List.mem_cons.mp h with rfl | h
    · exact hm (.head _)
    obtain ⟨o,ho,hx⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp hx with rfl | h
    · refine ⟨hm (.tail _ ho),side_step hv p ?_⟩
      obtain ⟨pre,post,rfl⟩ := List.append_of_mem ho
      let lead := if v % 2 == 1 then [Base.lead v p] else []
      let pairs := fun t => [Base.between t, Base.marker t]
      rw [he]
      simpa [squares, separated, lead, pairs, List.append_assoc] using
        (row_step (p := [Base.fork v] ++ lead ++ [Base.marker a] ++ pre.flatMap pairs)
          (x := Base.between o) (y := .marker o) (s := post.flatMap pairs ++ [.merge v]))
    · obtain rfl := List.mem_singleton.mp h
      exact hm (.tail _ ho)

theorem branch_info {f : Matrix} {x : Base} (hx : x ∈ f.order) : branchInfo f x := by
  simp only [Matrix.order, List.mem_append, List.mem_reverse, List.mem_flatMap] at hx
  rcases hx with (⟨v,hv,h⟩ | ⟨j,_,h⟩) | ⟨v,hv,h⟩
  · simp only [List.mem_singleton] at h
    rcases h with ((rfl | h) | rfl) | h
    · exact hv
    · exact inside_info hv true h
    · exact hv
    · unfold bridgeList at h
      split at h
      · rename_i hp
        obtain rfl := List.mem_singleton.mp h
        exact ⟨hv,eq_of_beq hp⟩
      · contradiction
  · have clear : ∀ b ∈ f.choices j, branchInfo f b := by
      intro b hb
      unfold Matrix.choices at hb
      split at hb
      · contradiction
      split at hb
      · obtain rfl := List.mem_singleton.mp hb
        trivial
      cases hr : f.row j <;> simp [hr, separated] at hb
      rcases hb with rfl | ⟨_,_,rfl | rfl⟩ <;> trivial
    simp only [Matrix.block, List.mem_append, List.mem_singleton] at h
    rcases h with (rfl | h) | h
    · trivial
    · exact clear _ h
    · split at h
      · obtain rfl := List.mem_singleton.mp h
        trivial
      · contradiction
  · exact inside_info hv false h

end Lax512824Proofs.GeoRoles.PrinterProof
