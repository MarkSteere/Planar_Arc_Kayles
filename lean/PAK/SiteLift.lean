import PAK.SiteBands
import PAK.SiteData

/-! Coverage of the site certificates by the actual wires and vertices. -/
namespace PAK.Geometry.Site
open Data Lax68.StraightLineDrawings

variable {h : ℕ} {k l : Fin 38} (hh : h = 4 ∨ h = 8)

def raw {h : ℕ} : SiteV h → ZP
  | .inl _ => a
  | .inr (.inl _) => b
  | .inr (.inr ⟨(k,v),_⟩) => pt h k v.val

theorem coord {v : ℕ} (hv : v < (copy h k).n) : pt h k v ∈ coords h k :=
  List.mem_map.mpr ⟨v,List.mem_range.mpr hv,rfl⟩

include hh

theorem local_check (k : Fin 38) :
    ((∀ p ∈ coords h k, within k p = true) ∧ (coords h k).Nodup) ∧
    (∀ e ∈ lines h k, (∀ v ∈ a::b::coords h k, clearPoint e v = true) ∧
      ∀ f ∈ lines h k, clearPair e f = true) := by
  have c := all_valid hh k
  simpa only [valid, Bool.and_eq_true, List.all_eq_true,decide_eq_true_eq] using c

theorem inside {v : ℕ} (hv : v < (copy h k).n) : within k (pt h k v) = true :=
  (local_check hh k).1.1 _ (coord hv)

theorem coord_unique {v w : ℕ} (hv : v < (copy h k).n) (hw : w < (copy h l).n)
    (eq : pt h k v = pt h l w) : k = l ∧ v = w := by
  have e := distinct_band (inside hh hv) (eq.symm ▸ inside hh hw)
  subst l
  have f := List.inj_on_of_nodup_map (show ((List.range (copy h k).n).map (pt h k)).Nodup
    from (local_check hh k).1.2)
  exact ⟨rfl,f (List.mem_range.mpr hv) (List.mem_range.mpr hw) eq⟩

theorem raw_inj : Function.Injective (raw (h := h)) := by
  have ab : a ≠ b := by decide
  have na (k : Fin 38) (v : Fin 43) : a ≠ pt h k v.val := by
    intro e
    have z := congrArg Prod.fst e
    simp only [pt, a, xy] at z
    omega
  have nb (k : Fin 38) (v : Fin 43) : b ≠ pt h k v.val := by
    intro e
    have z := congrArg Prod.snd e
    simp only [pt, b, xy] at z
    omega
  rintro (⟨⟩|⟨⟩|⟨⟨k,v⟩,hv⟩) (⟨⟩|⟨⟩|⟨⟨l,w⟩,hw⟩) eq
  · rfl
  · exact (ab eq).elim
  · exact (na l w eq).elim
  · exact (ab eq.symm).elim
  · rfl
  · exact (nb l w eq).elim
  · exact (na k v eq.symm).elim
  · exact (nb k v eq.symm).elim
  · obtain ⟨rfl,ev⟩ := coord_unique hh (k := k) (l := l) (v := v.val) (w := w.val) hv hw eq
    cases Fin.ext ev
    rfl

/-- Oriented wires have a slot. The second endpoint is always a tree vertex. -/
theorem covered {x y : SiteV h} (e : SiteWire h x y) :
    ∃ k, (raw x,raw y) ∈ lines h k ∧ Belongs k (raw x) ∧ within k (raw y) = true := by
  cases e with
  | entrance k v hv hk m =>
    refine ⟨k,?_,.inl rfl,inside hh hv⟩
    change (a,pt h k v.val) ∈ lines h k
    rw [m]
    simp [lines,hk]
  | exit k v hv mark =>
    refine ⟨k,?_,.inr (.inl rfl),inside hh hv⟩
    change (b,pt h k v.val) ∈ lines h k
    simp only [lines,List.mem_append]
    left
    right
    rcases mark with ⟨lo,hi,m⟩|⟨lo,m⟩
    · rw [if_neg (by omega),if_pos lo]
      exact List.mem_map.mpr ⟨v.val,List.mem_filterMap.mpr ⟨some v.val,m,rfl⟩,rfl⟩
    · rw [if_pos lo,m]
      exact List.mem_singleton_self _
  | tree k u v hu hv link =>
    refine ⟨k,?_,.inr (.inr (inside hh hu)),inside hh hv⟩
    change (pt h k u.val,pt h k v.val) ∈ lines h k
    simp only [lines,List.mem_append]
    right
    exact List.mem_map.mpr ⟨(u.val,v.val-1),List.mem_zipIdx_iff_getElem?.mpr link.2,
      Prod.ext rfl (congrArg (pt h k) (Nat.sub_add_cancel link.1))⟩

end PAK.Geometry.Site
