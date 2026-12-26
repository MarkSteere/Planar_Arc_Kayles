import PAK.Rows
import PAK.Construction

/-! A two-coloring on the whole ambient graph. In particular it restricts
to the graph on the live vertices, including the special starting site. -/
namespace PAK.Construction
open Lax366914 PAK.Data
variable {n : ℕ}

def colors (c : Fin n → Bool) : Vertex n → Bool
  | .inl i => c i
  | .inr (.inl i) => c i
  | .inr (.inr (i,k,v)) =>
    let r := copy (lab c i) k
    if r.color v.val = r.color r.x then !(c i) else c i

variable {D : Geography.Input} {c : Fin D.n → Bool}

private theorem mark_opposite (i : Fin n) (k : Fin 38) (v : Fin 43) (c : Fin n → Bool)
    (hv : (copy (lab c i) k).mark v.val) : c i ≠ colors c (limb i k v) := by
  have hi := label_cases c i
  have hm := mark_color hi (valid_index hi k) hv
  change c i ≠ if (copy (lab c i) k).color v.val = (copy (lab c i) k).color
      (copy (lab c i) k).x then !(c i) else c i
  unfold copy
  rw [if_pos hm]
  cases c i <;> decide

private theorem wire_colors (hc : Geography.Bipartition D c)
    {u v : Vertex D.n} (h : Wire D c u v) : colors c u ≠ colors c v := by
  cases h with
  | route i j arc => exact hc i j arc
  | entrance i k v _ hm => exact mark_opposite i k v c (.inl hm)
  | exit i k v hm =>
    apply mark_opposite
    rcases hm with ⟨_, _, hy⟩ | ⟨_, hx⟩
    · exact .inr hy
    · exact .inl hx
  | tree i k u v parent =>
    have hi := label_cases c i
    have he : (copy (lab c i) k).color u.val ≠ (copy (lab c i) k).color v.val :=
      edge_color hi (valid_index hi k) parent
    simp only [limb, colors]
    generalize (copy (lab c i) k).color u.val = a at *
    generalize (copy (lab c i) k).color v.val = b at *
    generalize (copy (lab c i) k).color (copy (lab c i) k).x = d
    cases a <;> cases b <;> cases d <;> simp_all

theorem bipartite (hc : Geography.Bipartition D c) (u v : Vertex D.n)
    (h : (graph D c).Adj u v) : colors c u ≠ colors c v := by
  rcases h.2 with ha | ha
  · exact wire_colors hc ha
  · exact (wire_colors hc ha).symm

end PAK.Construction
