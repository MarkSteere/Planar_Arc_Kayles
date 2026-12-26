import PAK.Available
import PAK.Entry

/-!
# Answering an entrance spoke when both posts are present

The reply consumes the exit of the same site. For a shared copy we
can play its own exit mark, except at the one missing column, where
the first private exit gives the required complement.
-/
namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

variable {D : Geography.Input} {c : Fin D.n → Bool} {hc : Geography.Bipartition D c}
  {S : Finset (Vertex D.n)} {i : Fin D.n} {k : Fin 38} {v : Fin 43}
local notation "L" => layout D c hc

private theorem erase_both_unique {n : ℕ} {a b : Finset (Fin n)} (i : Fin n)
    (u : Posts.Unique a b) : Posts.Unique (a.erase i) (b.erase i) := by
  intro x hx nx y hy ny
  obtain ⟨xi,xb⟩ := Finset.mem_erase.mp hx
  obtain ⟨yi,yb⟩ := Finset.mem_erase.mp hy
  exact u x xb (fun h => nx (Finset.mem_erase.mpr ⟨xi,h⟩)) y yb
    (fun h => ny (Finset.mem_erase.mpr ⟨yi,h⟩))

private theorem erase_both_charge (hb : i ∈ (L).B S) :
    (L).charge (((L).A S).erase i \ ((L).B S).erase i) = (L).H S := by
  have eq : ((L).A S).erase i \ ((L).B S).erase i = (L).A S \ (L).B S := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    grind
  rw [eq, Board.H]

private theorem after_both (rs : regular D c hc S) {l : Fin 38} {w : Fin 43} :
    (L).After (regular D c hc) (remove (remove S (A i) (limb i k v)) (B i) (limb i l w)) := by
  let T := remove S (A i) (limb i k v)
  apply after_posts rs
  · exact (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
  · obtain ⟨ta,tb,_⟩ := (L).entrance S i (no_post D c hc i k v)
    obtain ⟨ua,ub,_⟩ := (L).exit_spoke T i (no_post D c hc i l w)
    change Posts.Unique ((L).A (remove T ((L).b i) _)) ((L).B (remove T ((L).b i) _))
    rw [ua, ub]
    unfold T
    change Posts.Unique ((L).A (remove S ((L).a i) _)) (((L).B (remove S ((L).a i) _)).erase i)
    rw [ta,tb]
    exact erase_both_unique i rs.2.1
  · intro j m h
    have ne : j ≠ i := by
      rintro rfl
      simp [active, remove] at h
    unfold slice
    congr 1
    ext x
    simp only [Finset.mem_filter, remove, Finset.mem_erase]
    simp [limb, A, B, ne]

private theorem same_copy {u : Fin 43} {j : Fin 4} (hi : intact c S i k)
    (sm : index (lab c i) k < 4) (x : v.val = (copy (lab c i) k).x)
    (y : (copy (lab c i) k).ys[j.val]? = some (some u.val)) :
    limb i k u ≠ limb i k v ∧
    (L).forest S ^^^ value (graph D c) (remove ((L).P S) (limb i k v) (limb i k u)) = j.val := by
  have hh := label_cases c i
  have hq := valid_index hh k
  constructor
  · have distinct := (List.nodup_cons.mp (row_spec hh hq).2.2.1).1
    intro eq
    have uv : u = v := by simpa [limb] using eq
    subst u
    apply distinct
    exact List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? y,x ▸ rfl⟩
  · unfold intact at hi
    rw [forest_remove, hi, x]
    unfold copy
    rw [(Tree.intact hh hq).1]
    exact (Tree.exit hh (i := ⟨_, sm⟩) (j := j) y).2.2

/-- Every required two-bit offset has a legal exit answer. The forest here
is measured from the position before either move. -/
private theorem both_mark (all : ∀ l, intact c S i l) (hb : i ∈ (L).B S)
    (hk : k.val < 32) (x : v.val = (copy (lab c i) k).x) (j : Fin 4) :
    let T := remove S ((L).a i) (limb i k v)
    ∃ y ∈ (L).P T, ((L).b i,y) ∈ moves (L).graph T ∧
      (L).forest S ^^^ value (L).graph (((L).P T).erase y) = j.val := by
  let T := remove S ((L).a i) (limb i k v)
  let q := index (lab c i) k
  have hh := label_cases c i
  have hq := valid_index hh k
  obtain ⟨_,tb,tp⟩ := (L).entrance S i (no_post D c hc i k v)
  have b : (L).b i ∈ T := (L).mem_B.mp (tb ▸ hb)
  have live (l : Fin 38) (ne : l ≠ k) : intact c T i l := by
    unfold intact T remove
    rw [slice_erase_other _ (.inr ne)]
    have g := all l
    unfold intact at g
    rw [← g]
    unfold slice
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    simp [layout, A, limb]
  have first : (L).forest S ^^^ value (L).graph (((L).P S).erase (limb i k v)) = q := by
    have full := all k
    unfold intact at full
    change (L).forest S ^^^ value (graph D c) _ = _
    rw [forest_erase, full, x]
    unfold copy
    rw [(Tree.intact hh hq).1]
    exact (Tree.intact hh hq).2.1
  change ∃ y ∈ (L).P T, ((L).b i,y) ∈ moves (L).graph T ∧
      (L).forest S ^^^ value (L).graph (((L).P T).erase y) = j.val
  by_cases priv : k.val < 24
  · have high : Exits.U (lab c i) q := by
      refine ⟨?_,hq⟩
      unfold q index
      rw [if_pos priv]
      split <;> omega
    have table := realizes (hc := hc) (i := i) (S := T)
      (fun l hl => live l (by intro e; subst l; omega))
    obtain ⟨y,hy,legal,d⟩ := Exits.high_spoke hh (Exits.high_reply hh high j.isLt).1
      (L).sub b table
    refine ⟨y,hy,legal,?_⟩
    have a : (L).forest S ^^^ value (L).graph ((L).P T) = q := by
      unfold T
      rw [tp,first]
    rw [← Nat.xor_xor_cancel_left (value (L).graph ((L).P T))
      (value (L).graph (((L).P T).erase y)), d, ← Nat.xor_assoc, a, Nat.xor_xor_cancel_left]
  · have sm : q < 4 := by unfold q index; rw [if_neg priv, if_pos hk]; omega
    have hq4 : 24 ≤ k.val := Nat.le_of_not_lt priv
    have other := private_mark (hc := hc) 0
      (live (privateSlot 0) (by simp only [privateSlot, Ne, Fin.ext_iff]; omega))
    have tp' : (L).P T = ((L).P S).erase (limb i k v) := tp
    rw [tp']
    apply Exits.joint_spoke hh ⟨q,sm⟩ j (tp' ▸ (L).sub (S := T)) b first
    · intro d tab
      obtain ⟨u,hu,adj,_,ys⟩ := shared_mark (hc := hc) hq4 hk rfl (all k) tab
      obtain ⟨ne,eq⟩ := same_copy (hc := hc) (j := j) (all k) sm x ys
      exact ⟨_,Finset.mem_erase.mpr ⟨ne,hu⟩,adj,eq⟩
    · obtain ⟨w,hw,adj,offset⟩ := other
      rw [← tp']
      exact ⟨_,hw,adj,offset⟩

variable (D c hc)

/-- The answer to an entrance attack at an undamaged site deletes its
remaining post. All copies at that site are then detached, the charge
stays fixed and the forest change cancels the restricted game change. -/
theorem both
    (degree : Goal.degree D) : Goal.both D c hc := by
  intro S i x rs ha hb hx adj
  obtain ⟨k,v,rfl,hk,e⟩ := entrance_neighbor hx adj
  have all := rs.2.2 i
  rw [site, if_pos (show A i ∈ S from (L).mem_A.mp ha),
    if_pos (show B i ∈ S from (L).mem_B.mp hb)] at all
  let T := remove S ((L).a i) (limb i k v)
  let g' := Posts.g D (((L).A S).erase i) (((L).B S).erase i)
  have low : (L).g S ^^^ g' < 4 := by
    have s : (L).g S ≤ 2 := Posts.bound D rs.2.1 degree
    have t : g' ≤ 2 := Posts.bound D (erase_both_unique i rs.2.1) degree
    exact Nat.xor_lt_two_pow (n := 2) (by omega) (by omega)
  obtain ⟨y,hy,legal,d⟩ := both_mark all hb hk e ⟨_,low⟩
  have edge := ((mem_moves _).mp legal).2.2
  obtain ⟨l,w,rfl,_⟩ := exit_limb hy edge
  let U := remove T ((L).b i) (limb i l w)
  refine ⟨_,legal,after_both rs,?_⟩
  obtain ⟨ta,tb,_⟩ := (L).entrance S i (no_post D c hc i k v)
  obtain ⟨ua,ub,up⟩ := (L).exit_spoke T i (no_post D c hc i l w)
  have ae : (L).A U = ((L).A S).erase i := ua.trans ta
  have be : (L).B U = ((L).B S).erase i := by rw [ub, show (L).B T = _ from tb]
  have gU : (L).g U = g' := by unfold Board.g; rw [ae,be]
  have hU : (L).H U = (L).H S := by
    unfold Board.H
    rw [ae,be]
    exact erase_both_charge hb
  change (L).forest S ^^^ (L).forest U =
    ((L).g S ^^^ (L).g U) ^^^ ((L).H S ^^^ (L).H U)
  rw [gU,hU,Nat.xor_self,Nat.xor_zero, show (L).forest U =
    value (L).graph (((L).P T).erase (limb i l w)) from congrArg (value _) up]
  exact d

end PAK.Core
