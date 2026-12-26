import PAK.Winner
import PAK.Bipartition
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! A vertex of a tree copy has at most one spoke, even in a shared copy. -/
namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open scoped Classical

variable (D : Geography.Input) (c : Fin D.n → Bool)
local notation "G" => boardGraph D c

theorem board_bipartite (hc : Geography.Bipartition D c) : (G).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun x => if colors c x.val then (1 : Fin 2) else 0) ?_⟩
  intro x y e
  have h := Construction.bipartite hc x.val y.val e
  cases hx : colors c x.val <;> cases hy : colors c y.val <;> simp_all

private theorem mark_distinct {h : ℕ} (hh : h = 4 ∨ h = 8) (k : Fin 38)
    {v : ℕ} (hy : some v ∈ (copy h k).ys) : v ≠ (copy h k).x := by
  have nodup : (copy h k).marks.Nodup := (row_spec hh (valid_index hh k)).2.2.1
  intro eq
  exact (List.nodup_cons.mp nodup).1 (List.mem_filterMap.mpr ⟨some v,hy,eq ▸ rfl⟩)

theorem limb_degree (i : Fin D.n) (k : Fin 38) (v : Fin 43)
    (hv : limb i k v ∈ live D c) : (G).degree ⟨limb i k v,hv⟩ ≤ 4 := by
  let s := (G).neighborFinset ⟨limb i k v,hv⟩
  let r := copy (lab c i) k
  let f (t : ℕ) := limb i k (⟨t % 43, Nat.mod_lt _ (by decide)⟩ : Fin 43)
  let post := if k.val < 32 ∧ v.val = r.x then A i else B i
  let spoke : Finset (Vertex D.n) := if v.val ∈ r.marks then {post} else ∅
  have bound : v.val < r.n := (Finset.mem_filter.mp hv).2.2
  have mem (w : Fin 43) (hw : r.link v.val w.val ∨ r.link w.val v.val) :
      limb i k w ∈ (r.neighbors v.val).image f := by
    refine Finset.mem_image.mpr ⟨w.val,(r.mem_neighbors _ _).mpr hw,?_⟩
    exact congrArg (limb i k) (Fin.ext (Nat.mod_eq_of_lt w.isLt))
  have withPost (p : Vertex D.n) (m : r.mark v.val) (e : p = post) : p ∈ spoke := by
    rw [show spoke = {post} from if_pos ((r.mem_marks _).mpr m)]
    exact Finset.mem_singleton.mpr e
  have hh := label_cases c i
  have sub : s.image Subtype.val ⊆ (r.neighbors v.val).image f ∪ spoke := by
    intro y hy
    obtain ⟨⟨y,ly⟩,adj,rfl⟩ := Finset.mem_image.mp hy
    have a : (graph D c).Adj (limb i k v) y := ((G).mem_neighborFinset _ _).mp adj
    apply Finset.mem_union.mpr
    change y ∈ _ ∨ y ∈ _
    rcases a.2 with e|e
    · cases e with
      | tree _ _ _ w link => exact .inl (mem w (.inl link))
    · cases e with
      | tree _ _ w _ link => exact .inl (mem w (.inr link))
      | entrance _ _ _ hk mark =>
        exact .inr (withPost _ (.inl mark) (if_pos ⟨hk,mark⟩).symm)
      | exit _ _ _ mark =>
        rcases mark with ⟨_,_,hy⟩|⟨hk,eq⟩
        · exact .inr (withPost _ (.inr hy)
            (if_neg (fun q => mark_distinct hh k hy q.2)).symm)
        · exact .inr (withPost _ (.inl eq) (if_neg (fun q => (Nat.not_lt.mpr hk) q.1)).symm)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  change s.card ≤ 4
  rw [← Finset.card_image_of_injective s Subtype.val_injective]
  have sp : spoke.card = if v.val ∈ r.marks then 1 else 0 := by
    unfold spoke
    split <;> simp
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [sp]
  exact (Nat.add_le_add (Finset.card_image_le) (Nat.le_refl _)).trans (neighbor_bound hh (valid_index hh k) bound)

end PAK.Core
