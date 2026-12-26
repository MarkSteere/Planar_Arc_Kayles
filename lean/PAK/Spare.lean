import PAK.Attack
import PAK.Routes
import PAK.Early

/-! A high internal attack at a site with just its entrance.
An attack on an intact copy asks for a private index, which has three
copies. If a remnant was hit, any intact copy is already a different one. -/
namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

private def slot (j : Fin 8) (l : Fin 3) : Fin 38 := ⟨3*j.val + l.val, by omega⟩

private theorem private_triple {h q : ℕ} (hh : h = 4 ∨ h = 8)
    (hu : Exits.U h q) :
    ∃ a b d : Fin 38, a.val < 24 ∧ b.val < 24 ∧ d.val < 24 ∧
    index h a = q ∧ index h b = q ∧ index h d = q ∧ a ≠ b ∧ b ≠ d ∧ a ≠ d := by
  have all : ∀ p : Fin 16, Exits.U h p.val →
      ∃ j : Fin 8, ∀ l : Fin 3, index h (slot j l) = p.val := by
    rcases hh with rfl|rfl <;> decide +kernel
  obtain ⟨j,hj⟩ := all ⟨q,hu.2.1⟩ hu
  refine ⟨slot j 0,slot j 1,slot j 2,?_,?_,?_,hj 0,hj 1,hj 2,?_,?_,?_⟩ <;>
    simp [slot, Fin.ext_iff] <;> omega

variable {D : Geography.Input} {c : Fin D.n → Bool} {hc : Geography.Bipartition D c}
  {S : Finset (Vertex D.n)} {i : Fin D.n} {k : Fin 38} {u v : Fin 43}
local notation "L" => layout D c hc
local notation "T" => remove S (limb i k u) (limb i k v)
local notation "delta" => Board.forest L S ^^^ value (graph D c) (remove (Board.P L S) (limb i k u) (limb i k v))

theorem spare (rs : regular D c hc S) (ha : A i ∈ S) (hb : B i ∉ S)
    (m : Hit c S i k u v) {q : ℕ} (hq : q < 16) (block : q / 4 ≠ lab c i / 4)
    (need : q < 4 → ¬ Exits.U (lab c i) delta) :
    ∃ l : Fin 38, l ≠ k ∧ l.val < 32 ∧ index (lab c i) l = q ∧ intact c S i l := by
  by_cases old : intact c S i k
  · have high : Exits.U (lab c i) delta := by
      rw [show delta = _ from forest_remove D c hc S i k u v]
      exact hit_high m old
    have big : 4 ≤ q := le_of_not_gt (fun h => need h high)
    obtain ⟨a,b,d,la,lb,ld,ea,eb,ed,ab,bd,ad⟩ :=
      private_triple (label_cases c i) ⟨big,hq,block⟩
    have only := rs.2.2 i
    rw [site, if_pos ha, if_neg hb] at only
    by_contra nope
    have bad (l : Fin 38) (le : l.val < 24) (e : index (lab c i) l = q) (ne : l ≠ k) :
        exception c S i l :=
      ⟨by omega,fun f => nope ⟨l,ne,by omega,e,f⟩⟩
    by_cases ak : a = k
    · subst k
      exact bd (only.2.2 b d (bad b lb eb ab.symm) (bad d ld ed ad.symm) (eb.trans ed.symm))
    by_cases bk : b = k
    · subst k
      exact ad (only.2.2 a d (bad a la ea ab) (bad d ld ed bd.symm) (ea.trans ed.symm))
    exact ab (only.2.2 a b (bad a la ea ak) (bad b lb eb bk) (ea.trans eb.symm))
  · obtain ⟨l,hl,el,f⟩ := intact_supply rs ha hb hq block
    exact ⟨l,fun e => old (e ▸ f),hl,el,f⟩

/-- After answering at the last post, all surviving pieces of this site
detach, including any exceptional copies elsewhere at the site. -/
private theorem after_spare (rs : regular D c hc S) (hb : B i ∉ S)
    {l : Fin 38} {w : Fin 43} :
    (L).After (regular D c hc) (remove T (A i) (limb i l w)) := by
  have sub : remove T (A i) (limb i l w) ⊆ S :=
    (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
  apply after_posts rs sub
  · obtain ⟨ta,tb,_⟩ := (L).internal S (no_post D c hc i k u) (no_post D c hc i k v)
    obtain ⟨ua,ub,_⟩ := (L).entrance T i (no_post D c hc i l w)
    change Posts.Unique ((L).A (remove T ((L).a i) _)) ((L).B (remove T ((L).a i) _))
    rw [ua,ub,ta,tb]
    have preserves (j : Fin D.n) (hj : j ∈ (L).B S) (h : j ∉ ((L).A S).erase i) :
        j ∉ (L).A S := fun a =>
      h (Finset.mem_erase.mpr ⟨fun e => hb (e ▸ (L).mem_B.mp hj),a⟩)
    exact fun j hj h₁ m hm h₂ => rs.2.1 j hj (preserves j hj h₁) m hm (preserves m hm h₂)
  · intro j m active'
    have ne : j ≠ i := by
      rintro rfl
      rcases active' with ⟨a,_⟩ | ⟨b,_⟩
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp a).2).1 rfl
      · exact hb (sub b)
    unfold slice
    congr 1
    ext x
    simp only [Finset.mem_filter, remove, Finset.mem_erase]
    simp [limb, A, ne]

theorem high_at_entrance (rs : regular D c hc S) (ha : A i ∈ S) (hb : B i ∉ S)
    (he : (limb i k u, limb i k v) ∈ moves (L).graph ((L).P S))
    (hi : 4 ≤ delta) : (L).Reply (regular D c hc) S T := by
  have m := hit he
  have bound : delta < 16 := by
    rw [forest_remove]
    exact hit_bound (rs.2.2 i) m
  apply Board.internal_entrance_reply ((L).mem_A.mpr ha) (fun h => hb ((L).mem_B.mp h)) he hi bound
  intro q hq block need
  obtain ⟨l,ne,hl,eq,ok⟩ := spare rs ha hb m hq block need
  have full : intact c T i l := by
    unfold intact
    rw [slice_remove_other (.inr ne)]
    exact ok
  have hh := label_cases c i
  have idx := valid_index hh l
  let t := copy (lab c i) l
  have hx : t.x ∈ slice T i l := by
    rw [show slice T i l = Tree.full t from full]
    exact Finset.mem_range.mpr (mark_spec hh idx (.inl rfl)).1
  obtain ⟨w,hw,ex⟩ := Finset.mem_image.mp hx
  refine ⟨limb i l w, (L).mem_P.mpr ⟨(Finset.mem_filter.mp hw).2, no_post D c hc i l w⟩,
    ⟨by simp [layout,A,limb], .inl (.entrance i l w hl ex)⟩, after_spare rs hb, ?_⟩
  refine (forest_erase D c hc T i l w).trans ?_
  rw [intact_value full, show slice T i l = Tree.full t from full, ex]
  exact (Tree.intact hh idx).2.1.trans eq

end PAK.Core
