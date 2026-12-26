import Lax512824Proofs.GeoRoles.Graph

/-!
An external gap runs from the pick, a bend or an exit port to an
entry port, a bend or the marker. Both ends are squares and the gap
midpoint is a circle.
-/
namespace Lax512824Proofs.GeoRoles

def GapSource : Site → Prop
  | .base (.pick _) | .box _ .g | .box _ .h | .bend _ => True
  | _ => False

def GapTarget : Site → Prop
  | .base (.marker _) | .box _ .a | .box _ .b | .bend _ => True
  | _ => False

private theorem step_limits {α : Type} {x y a b : α} {xs : List α}
    (he : (a,b) ∈ steps (x :: xs ++ [y])) :
    a ∈ x :: xs ∧ b ∈ xs ++ [y] := by
  unfold steps at he
  rw [show (x :: xs ++ [y]).tail = xs ++ [y] from rfl] at he
  have eq : (x :: xs ++ [y]).zip (xs ++ [y]) = (x :: xs).zip (xs ++ [y]) := by
    simpa using (List.zip_append (l₁ := x :: xs) (r₁ := [y])
      (l₂ := xs ++ [y]) (r₂ := []) (by simp))
  rw [eq] at he
  exact List.of_mem_zip he

private theorem leg_shape {r : Order} {forward : Bool} {cs : List Box}
    {key : Box → Nat} {enter leave : Part} {p : Passage}
    (hp : p ∈ orderedLeg r forward cs key enter leave) :
    ∃ c, p = (.box c enter, .box c leave) := by
  obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hp
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
  exact ⟨c,rfl⟩

theorem gap_kinds (r : Order) (cs : List Box) (o : Occ) (g : Site × Site)
    (hg : g ∈ gaps r cs o) : GapSource g.1 ∧ GapTarget g.2 := by
  obtain ⟨⟨a,b⟩, h, rfl⟩ := List.mem_map.mp hg
  simp only [passages, List.cons_append, List.nil_append] at h
  obtain ⟨ha,hb⟩ := step_limits h
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc] at ha hb
  constructor
  · rcases ha with rfl | h | rfl | h
    · trivial
    · split at h <;> obtain ⟨_, rfl⟩ := leg_shape h <;> trivial
    · trivial
    · split at h <;> obtain ⟨_, rfl⟩ := leg_shape h <;> trivial
  · rcases hb with h | rfl | h | rfl
    · split at h <;> obtain ⟨_, rfl⟩ := leg_shape h <;> trivial
    · trivial
    · split at h <;> obtain ⟨_, rfl⟩ := leg_shape h <;> trivial
    · trivial

private theorem source_square (s : Site) (h : GapSource s) : s.square = true := by
  cases s with
  | base b => cases b <;> first | rfl | contradiction
  | box _ part => cases part <;> first | rfl | contradiction
  | bend _ => rfl

private theorem target_square (s : Site) (h : GapTarget s) : s.square = true := by
  cases s with
  | base b => cases b <;> first | rfl | contradiction
  | box _ part => cases part <;> first | rfl | contradiction
  | bend _ => rfl

theorem gap_colors (r : Order) (cs : List Box) (o : Occ) (g : Site × Site)
    (hg : g ∈ gaps r cs o) (e : Role × Role) (he : e ∈ gapEdges g) :
    e.1.square ≠ e.2.square := by
  obtain ⟨hs,ht⟩ := gap_kinds r cs o g hg
  simp only [gapEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · simp [Role.square, source_square _ hs]
  · simp [Role.square, target_square _ ht]

theorem box_colors (c : Box) (e : Role × Role) (he : e ∈ boxEdges c) :
    e.1.square ≠ e.2.square := by
  obtain ⟨⟨x,y⟩, hp, rfl⟩ := List.mem_map.mp he
  have check : ∀ pair ∈ Part.edges, pair.1.square ≠ pair.2.square := by decide
  exact check (x,y) hp

end Lax512824Proofs.GeoRoles
