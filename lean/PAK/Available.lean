import PAK.Exit
import PAK.Early

/-!
# Realizing exit offsets on surviving copies

Use a fixed physical representative of each shared index and the exact
private occurrence requested. A table entry determines an actual surviving
mark, and its offset is evaluated in the whole forest.
-/
namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

def privateSlot (m : Fin 6) : Fin 38 := ⟨32 + m.val, by omega⟩

def sharedSlot (q : Fin 4) : Fin 38 := ⟨24 + 2 * q.val, by omega⟩

theorem private_index (h : ℕ) (m : Fin 6) :
    index h (privateSlot m) = Exits.J h m := by
  have l : 32 ≤ (privateSlot m).val := by simp [privateSlot]
  rw [index, if_neg (by omega), if_neg (by omega)]
  congr 1
  exact Fin.ext (by simp [privateSlot])

theorem shared_index (h : ℕ) (q : Fin 4) :
    index h (sharedSlot q) = q.val := by
  have e : (sharedSlot q).val = 24 + 2 * q.val := rfl
  rw [index,if_neg (by omega), if_pos (by omega)]
  omega

variable {D : Geography.Input} {c : Fin D.n → Bool} {hc : Geography.Bipartition D c}
  {S : Finset (Vertex D.n)} {i : Fin D.n} {k : Fin 38}
local notation "L" => layout D c hc

private theorem present_mark (hi : intact c S i k) {z : ℕ}
    (mark : (copy (lab c i) k).mark z) :
    ∃ v : Fin 43, limb i k v ∈ (L).P S ∧ v.val = z := by
  have hh := label_cases c i
  have mem : z ∈ slice S i k := by
    rw [show slice S i k = Tree.full _ from hi]
    exact Finset.mem_range.mpr (mark_spec hh (valid_index hh k) mark).1
  obtain ⟨v,hv,e⟩ := Finset.mem_image.mp mem
  exact ⟨v,(L).mem_P.mpr ⟨(Finset.mem_filter.mp hv).2, no_post D c hc i k v⟩,e⟩

theorem private_mark (m : Fin 6) (hi : intact c S i (privateSlot m)) :
    ∃ v : Fin 43, limb i (privateSlot m) v ∈ (L).P S ∧
      (L).graph.Adj ((L).b i) (limb i (privateSlot m) v) ∧
      (L).forest S ^^^ value (L).graph (((L).P S).erase (limb i (privateSlot m) v)) =
        Exits.J (lab c i) m := by
  obtain ⟨v,hv,e⟩ := present_mark (hc := hc) hi (.inl rfl)
  have le : 32 ≤ (privateSlot m).val := by simp [privateSlot]
  refine ⟨v,hv,⟨by simp [layout,B,limb], .inl (.exit i _ v (.inr ⟨le,e⟩))⟩,?_⟩
  have hh := label_cases c i
  have h := Tree.intact hh (valid_index hh (privateSlot m))
  unfold intact at hi
  change (L).forest S ^^^ value (graph D c) _ = _
  rw [forest_erase, hi, e]
  unfold copy
  rw [h.1,h.2.1,private_index]

theorem shared_mark {q j : Fin 4} {d : ℕ}
    (hk : 24 ≤ k.val) (lt : k.val < 32) (eq : index (lab c i) k = q.val)
    (hi : intact c S i k) (tab : Exits.table (lab c i) q j = some d) :
    ∃ v : Fin 43, limb i k v ∈ (L).P S ∧ (L).graph.Adj ((L).b i) (limb i k v) ∧
      (L).forest S ^^^ value (L).graph (((L).P S).erase (limb i k v)) = d ∧
      (copy (lab c i) k).ys[j.val]? = some (some v.val) := by
  have hh := label_cases c i
  have hq : q.val < 16 ∧ q.val / 4 ≠ lab c i / 4 := by omega
  have rc : copy (lab c i) k = row (lab c i) q.val := by rw [copy,eq]
  have pos : ∃ z, (row (lab c i) q.val).ys[j.val]? = some (some z) := by
    have len := (row_spec hh hq).2.2.2.2.1.trans (if_pos q.isLt)
    have bound : j.val < (row (lab c i) q.val).ys.length := by rw [len]; exact j.isLt
    have nz : (row (lab c i) q.val).ys[j.val]? ≠ some none :=
      fun e => by have n := tab.symm.trans ((exit_position hh q j).mp e); contradiction
    rw [List.getElem?_eq_getElem bound] at nz ⊢
    cases e : (row (lab c i) q.val).ys[j.val] with
    | none => exact (nz (congrArg some e)).elim
    | some z => exact ⟨z,rfl⟩
  obtain ⟨z,hz⟩ := pos
  have zy : some z ∈ (copy (lab c i) k).ys := by
    rw [rc]
    exact List.mem_of_getElem? hz
  obtain ⟨v,hv,ev⟩ := present_mark (hc := hc) hi (.inr zy)
  subst z
  refine ⟨v,hv,⟨by simp [layout,B,limb], .inl (.exit i _ v (.inl ⟨hk,lt,zy⟩))⟩,?_,by rw [rc,hz]⟩
  have val := (Tree.exit hh (i := q) (j := j) hz).1
  unfold intact at hi
  change (L).forest S ^^^ value (graph D c) _ = _
  rw [forest_erase, hi, rc, (Tree.intact hh hq).1]
  exact Option.some.inj (val.symm.trans tab)

theorem realizes (all : ∀ k : Fin 38, 24 ≤ k.val → intact c S i k) :
    Exits.Realizes (L).graph ((L).P S) ((L).b i) (lab c i) none := by
  constructor
  · intro m _
    obtain ⟨v,hv,adj,d⟩ := private_mark (hc := hc) m (all _ (by simp only [privateSlot]; omega))
    exact ⟨_,hv,adj,d⟩
  · intro q j d _ tab
    have hk : 24 ≤ (sharedSlot q).val := by simp [sharedSlot]
    have lt : (sharedSlot q).val < 32 := by simp only [sharedSlot]; omega
    obtain ⟨v,hv,adj,delta,_⟩ :=
      shared_mark (hc := hc) hk lt (shared_index _ q) (all _ hk) tab
    exact ⟨_,hv,adj,delta⟩

end PAK.Core
