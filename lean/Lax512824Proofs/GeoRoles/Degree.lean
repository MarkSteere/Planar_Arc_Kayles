import Lax512824Proofs.GeoRoles.BaseDegree
import Lax512824Proofs.GeoRoles.BoxCounts
import Lax512824Proofs.GeoRoles.GapCounts
import Lax512824Proofs.GeoRoles.GapEndsUnique

/-!
A gap uses one arc at each of its ends. A pick or marker has room
for one such arc, as does each of the four ports. The two ends at
a bend belong to different gaps. Every midpoint belongs to one gap.
-/
namespace Lax512824Proofs.GeoRoles

private def baseArcs (es : List (Base × Base)) : List (Role × Role) :=
  es.map fun (a,b) => (.site (.base a), .site (.base b))

private theorem base_count_at (es : List (Base × Base)) (b : Base) :
    incidence (.site (.base b)) (baseArcs es) = incidence b es := by
  induction es with
  | nil => simp [baseArcs, incidence]
  | cons e es ih =>
    obtain ⟨a,c⟩ := e
    simp [baseArcs, incidence, List.count_cons] at ih ⊢
    omega

private theorem away_from_base (es : List (Base × Base)) (x : Role)
    (h : ∀ b, x ≠ .site (.base b)) : incidence x (baseArcs es) = 0 := by
  unfold incidence
  apply Nat.add_eq_zero_iff.mpr
  constructor <;> apply List.count_eq_zero_of_not_mem <;>
    intro hx <;> obtain ⟨_, ha, rfl⟩ := List.mem_map.mp hx <;>
    obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp ha <;> exact h _ rfl

private theorem base_with_gaps (f : Matrix) (b : Base) :
    incidence b f.baseEdges + incidence (.site (.base b)) (f.diagram.links.flatMap gapEdges) ≤ 3 := by
  rw [site_gap_count]
  have hs := count_once (gap_sources_unique f) (.base b)
  have ht := count_once (gap_targets_unique f) (.base b)
  by_cases src : GapSource (.base b)
  · cases b <;> try contradiction
    rw [no_gap_dst f _ (by intro h; contradiction)]
    rename_i o
    have h := pick_degree f o
    omega
  rw [no_gap_src f _ src]
  by_cases dst : GapTarget (.base b)
  · cases b <;> try contradiction
    rename_i o
    have h := marker_degree f o
    omega
  rw [no_gap_dst f _ dst]
  simpa using base_degree f b

private theorem box_with_gaps (f : Matrix) (c : Box) (part : Part) :
    incidence (.site (.box c part)) (f.diagram.boxes.flatMap boxEdges) +
    incidence (.site (.box c part)) (f.diagram.links.flatMap gapEdges) ≤ 3 := by
  rw [site_gap_count]
  have hs := count_once (gap_sources_unique f) (.box c part)
  have ht := count_once (gap_targets_unique f) (.box c part)
  apply Nat.le_trans (Nat.add_le_add_right (box_count f c part) _)
  cases part <;>
    try rw [no_gap_src f _ (by intro h; contradiction)]
  all_goals try rw [no_gap_dst f _ (by intro h; contradiction)]
  all_goals
    first
    | decide
    | apply Nat.le_trans (Nat.add_le_add_left (show _ ≤ 1 by omega) _)
      decide

theorem Matrix.role_degree (f : Matrix) (x : Role) : incidence x f.diagram.arcs ≤ 3 := by
  change incidence x (baseArcs f.baseEdges ++ f.diagram.boxes.flatMap boxEdges ++
    f.diagram.links.flatMap gapEdges) ≤ 3
  rw [incidence_append, incidence_append]
  cases x with
  | mid a b =>
    rw [away_from_base _ _ (by simp), no_box_count _ _ (by simp)]
    have h := mid_gap_count f a b
    omega
  | site s =>
    cases s with
    | base b =>
      rw [base_count_at, no_box_count _ _ (by simp), Nat.add_zero]
      exact base_with_gaps f b
    | box c part =>
      rw [away_from_base _ _ (by simp), Nat.zero_add]
      exact box_with_gaps f c part
    | bend o =>
      rw [away_from_base _ _ (by simp), no_box_count _ _ (by simp), site_gap_count]
      have h := count_once (gap_sources_unique f) (.bend o)
      have k := count_once (gap_targets_unique f) (.bend o)
      omega

theorem role_degree (w : List Bool) (x : Role) : incidence x (build w).arcs ≤ 3 := by
  unfold build
  cases parse w with
  | none =>
    simp [invalid, Diagram.arcs, incidence, List.count_cons]
    split <;> split <;> decide
  | some f => exact f.role_degree x

end Lax512824Proofs.GeoRoles
