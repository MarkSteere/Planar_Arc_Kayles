import PAK.CoreBasics
import PAK.Change
import PAK.Routes

/-!
# Playing from a lone entrance

Every spoke from the entrance into the forest meets the x-mark of a
private entrance or shared copy. Its deletion produces an offset distinct
from the site's label, even when that copy was already damaged.
-/
namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

variable {D : Geography.Input} {c : Fin D.n → Bool} {hc : Geography.Bipartition D c}
  {S : Finset (Vertex D.n)} {i : Fin D.n}

local notation "L" => layout D c hc

/-- Identify the exact slot on the other end of an entrance spoke. -/
theorem entrance_neighbor {x : Vertex D.n} (hx : x ∈ (L).P S)
    (a : (L).graph.Adj ((L).a i) x) :
    ∃ (k : Fin 38) (v : Fin 43), x = limb i k v ∧ k.val < 32 ∧
      v.val = (copy (lab c i) k).x := by
  have outside := ((L).mem_P.mp hx).2
  change (graph D c).Adj (A i) x at a
  rcases a.2 with h | h
  · cases h with
    | entrance _ k v hk e => exact ⟨k,v,rfl,hk,e⟩
  · cases h with
    | route j _ _ => exact ((outside j).2 rfl).elim

/-- The offset at a surviving entrance mark of an intact or damaged copy
cannot coincide with the site's label. -/
theorem entry_offset (rs : regular D c hc S) (a : A i ∈ S) (b : B i ∉ S)
    {k : Fin 38} (hk : k.val < 32) {v : Fin 43} (hv : limb i k v ∈ S)
    (e : v.val = (copy (lab c i) k).x) :
    let r := copy (lab c i) k
    Tree.sg r (slice S i k) ^^^ Tree.sg r ((slice S i k).erase v.val) ≠ lab c i := by
  have hh := label_cases c i
  have hq := valid_index hh k
  dsimp only
  rw [e]
  by_cases ok : intact c S i k
  · unfold intact at ok
    have h := Tree.intact hh hq
    rw [ok]
    unfold copy
    rw [h.1, h.2.1]
    exact fun eq => hq.2 (congrArg (· / 4) eq)
  · have s := rs.2.2 i
    rw [site, if_pos a, if_neg b] at s
    have mem := slice_at.mpr hv
    have rem := (s.2.1 k ⟨hk,ok⟩).resolve_left (Finset.ne_empty_of_mem mem)
    exact (Tree.remnant hh hq rem).2.1

private theorem erase_unique {n : ℕ} {U V : Finset (Fin n)} {u : Fin n}
    (uniq : Posts.Unique U V) (h : u ∉ V) : Posts.Unique (U.erase u) V := by
  intro x hx h₁ y hy h₂
  apply uniq x hx _ y hy
  · exact fun a => h₂ (Finset.mem_erase.mpr ⟨fun e => h (e ▸ hy), a⟩)
  · exact fun a => h₁ (Finset.mem_erase.mpr ⟨fun e => h (e ▸ hx), a⟩)

private theorem postless_saved {k : Fin 38} {v : Fin 43} {j : Fin D.n} {l : Fin 38}
    (b : B i ∉ S)
    (h : active (remove S (A i) (limb i k v)) j l) :
    slice (remove S (A i) (limb i k v)) j l = slice S j l := by
  have ne : j ≠ i := by
    rintro rfl
    rcases h with ⟨a,_⟩ | ⟨e,_⟩
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp a).2).1 rfl
    · exact b (Finset.mem_erase.mp (Finset.mem_erase.mp e).2).2
  simp [slice, remove, A, limb, ne]
  rfl

variable (D c hc)

/-- After a move from an entrance-only site, neither post survives there.
All remaining vertices there detach. The forest offset omits the label. -/
theorem entry : Goal.entry D c hc := by
  intro S i x rs ha hb hx adj
  obtain ⟨k,v,rfl,hk,e⟩ := entrance_neighbor hx adj
  have a : A i ∈ S := (L).mem_A.mp ha
  have b : B i ∉ S := fun h => hb ((L).mem_B.mpr h)
  constructor
  · obtain ⟨eqA,eqB,_⟩ := (L).entrance S i (no_post D c hc i k v)
    refine after_posts rs ?_ ?_ ?_
    · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    · rw [eqA,eqB]
      exact erase_unique rs.2.1 hb
    · intro j l active'
      exact postless_saved b active'
  · change (L).forest S ^^^ value (graph D c) (((L).P S).erase (limb i k v)) ≠ lab c i
    rw [forest_erase]
    exact entry_offset rs a b hk ((L).sub hx) e

end PAK.Core
