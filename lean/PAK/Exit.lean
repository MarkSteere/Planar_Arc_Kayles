import PAK.Damage
import PAK.Change
import PAK.CoreBasics

/-! An exit move uses a shared mark or the root of a private exit copy. -/
namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

/-- The two ways an exit post can meet a copy. -/
def ExitMark (h : ℕ) (k : Fin 38) (v : Fin 43) : Prop :=
  (24 ≤ k.val ∧ k.val < 32 ∧ some v.val ∈ (copy h k).ys) ∨
  (32 ≤ k.val ∧ v.val = (copy h k).x)

variable {D : Geography.Input} {c : Fin D.n → Bool} {hc : Geography.Bipartition D c}
  {S : Finset (Vertex D.n)} {i : Fin D.n} {k : Fin 38} {v : Fin 43}
local notation "L" => layout D c hc

theorem exit_limb {x : Vertex D.n} (hx : x ∈ (L).P S) (e : (graph D c).Adj (B i) x) :
    ∃ k v, x = limb i k v ∧ ExitMark (lab c i) k v := by
  rcases x with j | j | ⟨j,k,v⟩
  · exact (((L).mem_P.mp hx).2 j).1 rfl |>.elim
  · exact (((L).mem_P.mp hx).2 j).2 rfl |>.elim
  · rcases e.2 with h | h
    · cases h with
      | exit _ _ _ mark => exact ⟨k,v,rfl,mark⟩
    · cases h

theorem exit_intact (rs : regular D c hc S) (hb : B i ∈ S)
    (hk : 24 ≤ k.val) : intact c S i k := by
  have s := rs.2.2 i
  simp only [site, hb, if_true] at s
  split at s
  · exact s k
  · simpa only [if_pos hk] using s k

theorem exit_offset {h : ℕ} (hh : h = 4 ∨ h = 8) (m : ExitMark h k v) :
    let r := copy h k
    let d := Tree.sg r (Tree.full r) ^^^ Tree.sg r ((Tree.full r).erase v.val)
    d = 3 ∨ Exits.U h d := by
  have hq := valid_index hh k
  have hi := Tree.intact hh hq
  dsimp only [copy]
  rw [hi.1]
  rcases m with ⟨lo,up,hy⟩ | ⟨hk,hx⟩
  · have sm : index h k < 4 := by rw [index, if_neg (by omega), if_pos up]; omega
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hy
    have len : (copy h k).ys.length = 4 :=
      (row_spec hh hq).2.2.2.2.1.trans (if_pos sm)
    have idx : (copy h k).ys[j]? = some (some v.val) := by
      rw [List.getElem?_eq_getElem hj, eq]
    exact .inr (Tree.exit hh (i := ⟨_, sm⟩) (j := ⟨j, hj.trans_eq len⟩) idx).2.1
  · rw [hx, show (copy h k).x = (row h (index h k)).x from rfl, hi.2.1]
    rw [index, if_neg (by omega), if_neg (by omega)]
    exact (Exits.private_spec hh _).2

theorem exit_delta (rs : regular D c hc S) (hb : B i ∈ S)
    (mark : ExitMark (lab c i) k v) :
    let d := (L).forest S ^^^ value (graph D c) (((L).P S).erase (limb i k v))
    d = 3 ∨ Exits.U (lab c i) d := by
  have hk : 24 ≤ k.val := mark.elim And.left (fun h => le_trans (by decide) h.1)
  have hi := exit_intact rs hb hk
  unfold intact at hi
  rw [forest_erase, hi]
  exact exit_offset (label_cases c i) mark

/-- If the attacked copy remains attached, it was shared and the new
slice is precisely an allowed first-mark deletion. If it detaches,
the surviving active copies retain all their vertices. -/
theorem after_exit (rs : regular D c hc S) (hb : B i ∈ S) (mark : ExitMark (lab c i) k v) :
    (L).After (regular D c hc) (remove S (B i) (limb i k v)) := by
  let T := remove S (B i) (limb i k v)
  have sub : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have uniq : Posts.Unique ((L).A T) ((L).B T) := by
    obtain ⟨a,b,_⟩ := (L).exit_spoke S i (no_post D c hc i k v)
    change Posts.Unique ((L).A (remove S ((L).b i) (limb i k v)))
      ((L).B (remove S ((L).b i) (limb i k v)))
    rw [a,b]
    exact fun u hu ha w hw hd =>
      rs.2.1 u (Finset.mem_erase.mp hu).2 ha w (Finset.mem_erase.mp hw).2 hd
  have drop (j : Fin D.n) (l : Fin 38) : slice (S.erase (B i)) j l = slice S j l := by
    unfold slice
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    simp [B, limb]
  have saved (j : Fin D.n) (l : Fin 38) (ne : j ≠ i ∨ l ≠ k) :
      slice T j l = slice S j l := by
    unfold T remove
    rw [slice_erase_other _ ne, drop]
  by_cases act : active T i k
  · have b : B i ∉ T := by simp [T, remove]
    obtain ⟨a,hk⟩ := act.resolve_right (fun t => b t.1)
    obtain ⟨lo,_,hy⟩ := mark.resolve_right (fun t => Nat.not_le.mpr hk t.1)
    apply after_damage rs sub uniq a b hk (fun j l _ => saved j l)
    · intro l _ _ _
      have init := rs.2.2 i
      rw [site, if_pos (sub a), if_pos hb] at init
      exact init l
    · intro d comp
      have full := exit_intact rs hb lo
      unfold intact at full
      unfold T remove at comp
      rw [slice_erase, drop, full] at comp
      exact Tree.Family.firstMark hy comp
  · apply after_posts rs sub uniq
    intro j l hl
    apply saved
    by_cases ji : j = i
    · subst j
      exact .inr (fun e => act (e ▸ hl))
    · exact .inl ji

theorem exit (D : Geography.Input) (c : Fin D.n → Bool) (hc : Geography.Bipartition D c) :
    Goal.exit D c hc := by
  intro S i x rs hi hx e
  obtain ⟨k,v,rfl,mark⟩ := exit_limb hx e
  have hb : B i ∈ S := (Board.mem_B _).mp hi
  exact ⟨after_exit rs hb mark, exit_delta rs hb mark⟩

end PAK.Core
