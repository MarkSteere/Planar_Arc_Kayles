import Lax366914Proofs.OneExitFacts
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

namespace Lax366914Proofs.OneExit
open Lax366914.Geography
open scoped Classical

/-- The output is free to choose any bijective numbering of the live labels. -/
structure Coding (G H : Input) where
  name : Fin H.n → Label G
  inj : Function.Injective name
  used : ∀ i, live G (name i)
  onto : ∀ a, live G a → ∃ i, name i = a
  start : name H.start = .start
  arc : ∀ i j, H.arc i j ↔ edge G (name i) (name j)

variable {G H : Input}

theorem name_output (G : Input) (L : List (Label G)) (hL : L.Nodup)
    (cov : ∀ a, a ∈ L ↔ live G a) :
    ∃ H : Input, word H =
      List.replicate L.length true ++ [false] ++ L.map (fun a => decide (a = .start)) ++
        L.flatMap (fun a => L.map fun b => decide (edge G a b)) ∧ Nonempty (Coding G H) := by
  obtain ⟨s,hs⟩ := List.mem_iff_get.mp ((cov .start).mpr True.intro)
  let H : Input := ⟨L.length,fun i j => edge G (L.get i) (L.get j),s⟩
  refine ⟨H,?_,⟨L.get,hL.injective_get,fun i => (cov _).mp (L.get_mem i),
    fun a ha => List.mem_iff_get.mp ((cov a).mpr ha),hs,fun _ _ => Iff.rfl⟩⟩
  have bit (i : Fin L.length) : decide (i = s) = decide (L.get i = .start) := by
    rw [← hs]
    simp only [hL.injective_get.eq_iff]
  have rows (l : List (Label G)) (hl : (List.finRange L.length).map L.get = l) :
      (List.finRange L.length).map (fun i => decide (i = s)) ++
        (List.finRange L.length).flatMap
          (fun i => (List.finRange L.length).map fun j => decide (edge G (L.get i) (L.get j))) =
      l.map (fun a => decide (a = .start)) ++
        l.flatMap (fun a => l.map fun b => decide (edge G a b)) := by
    subst l
    simp only [List.flatMap_map,List.map_map,Function.comp_def,bit]
  unfold word
  rw [List.append_assoc (List.replicate H.n true ++ [false]),List.append_assoc (List.replicate L.length true ++ [false])]
  exact congrArg (List.append (List.replicate L.length true ++ [false]))
    (rows L (List.map_get_finRange L))

namespace Coding
variable (C : Coding G H)

noncomputable def idOf (a : Label G) : Fin H.n :=
  if ha : live G a then Classical.choose (C.onto a ha) else H.start

theorem read {a : Label G} (ha : live G a) : C.name (C.idOf a) = a := by
  rw [idOf,dif_pos ha]
  exact Classical.choose_spec (C.onto a ha)

theorem lookup (i : Fin H.n) : C.idOf (C.name i) = i := C.inj (C.read (C.used i))

theorem index {i : Fin H.n} {a : Label G} (ha : C.name i = a) : C.idOf a = i := by
  rw [← ha,C.lookup]

theorem lift_arc (hG : OriginalClass G) {a b : Label G} (he : edge G a b) :
    H.arc (C.idOf a) (C.idOf b) := by
  obtain ⟨ha,hb⟩ := live_edge hG he
  rw [C.arc,C.read ha,C.read hb]
  exact he

theorem lift_path (hG : OriginalClass G) {a b : Label G} (he : edge G a b) :
    (underlying H).Reachable (C.idOf a) (C.idOf b) := by
  by_cases eq : C.idOf a = C.idOf b
  · rw [eq]
  · have hadj : (underlying H).Adj (C.idOf a) (C.idOf b) :=
      ⟨eq,.inl (C.lift_arc hG he)⟩
    exact hadj.reachable

end Coding
end Lax366914Proofs.OneExit
