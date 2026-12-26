import PAK.Regular

/-!
# Canonical core of a position
The surviving posts and everything reachable from them determine the core.
In particular, a regular decomposition has no freedom to retain an isolated
piece of a damaged copy.
-/

namespace PAK.Core
open Lax366914 PAK.Construction PAK.Data
open scoped Classical

section Canonical
variable {D : Geography.Input} {V : Type} (L : Board D V)

/-- Paths confined to S, starting at either post of any site. -/
inductive Attached (S : Finset V) : V → Prop where
  | a (i : Fin D.n) (ha : L.a i ∈ S) : Attached S (L.a i)
  | b (i : Fin D.n) (hb : L.b i ∈ S) : Attached S (L.b i)
  | step {x y : V} (hx : Attached S x) (e : L.graph.Adj x y) (hy : y ∈ S) :
      Attached S y

noncomputable def attached (S : Finset V) := S.filter (Attached L S)

variable {L} {S C T : Finset V} {v : V}

theorem Attached.mem (p : Attached L S v) : v ∈ S := by
  cases p <;> assumption

theorem Attached.mono (p : Attached L S v) (sub : S ⊆ C) : Attached L C v := by
  induction p with
  | a i h => exact .a i (sub h)
  | b i h => exact .b i (sub h)
  | step _ e h ih => exact .step ih e (sub h)

@[simp] theorem mem_attached : v ∈ attached L S ↔ Attached L S v :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun p => Finset.mem_filter.mpr ⟨p.mem,p⟩⟩

variable [DecidableEq V]

theorem separate_attached (L : Board D V) (S : Finset V) :
    L.Separate (attached L S) (S \ attached L S) := by
  refine ⟨Finset.disjoint_left.mpr (fun _ h t => (Finset.mem_sdiff.mp t).2 h), ?_, ?_⟩
  · intro x hx y hy h
    obtain ⟨hy, hn⟩ := Finset.mem_sdiff.mp hy
    exact hn (mem_attached.mpr (.step (mem_attached.mp hx) h hy))
  · intro x hx i
    obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
    constructor
    · rintro rfl
      exact hn (mem_attached.mpr (.a i hx))
    · rintro rfl
      exact hn (mem_attached.mpr (.b i hx))

theorem attached_subset_of_separate (h : L.Separate C T) :
    attached L (C ∪ T) ⊆ C := by
  intro v hv
  have p := mem_attached.mp hv
  clear hv
  induction p with
  | a i ha =>
    exact (Finset.mem_union.mp ha).resolve_right (fun f => (h.2.2 _ f i).1 rfl)
  | b i hb =>
    exact (Finset.mem_union.mp hb).resolve_right (fun f => (h.2.2 _ f i).2 rfl)
  | step _ e hy ih =>
    exact (Finset.mem_union.mp hy).resolve_right (fun f => h.2.1 _ ih _ f e)

end Canonical

section Physical

variable {D : Geography.Input} {c : Fin D.n → Bool}
  {hc : Geography.Bipartition D c} {S : Finset (Vertex D.n)}
  {i : Fin D.n} {k : Fin 38}
local notation "L" => layout D c hc
local notation "r" => copy (lab c i) k

/-- Reachability stated on the integer labels of one copy. -/
private def held (hc : Geography.Bipartition D c) (S : Finset (Vertex D.n))
    (i : Fin D.n) (k : Fin 38) (x : ℕ) : Prop :=
  ∃ w : Fin 43, w.val = x ∧ Attached (layout D c hc) S (limb i k w)

private theorem slot_of_mem {x : ℕ} (h : x ∈ slice S i k) :
    ∃ w : Fin 43, w.val = x ∧ limb i k w ∈ S := by
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
  exact ⟨w,rfl,(Finset.mem_filter.mp hw).2⟩

private theorem held_step {u v : ℕ}
    (hu : held hc S i k u) (e : (Tree.graph r).Adj u v) (hv : v ∈ slice S i k) :
    held hc S i k v := by
  obtain ⟨x,rfl,hx⟩ := hu
  obtain ⟨y,rfl,hy⟩ := slot_of_mem hv
  refine ⟨y,rfl,.step hx ⟨?_,?_⟩ hy⟩
  · intro eq
    exact e.1 (congrArg Fin.val (show x = y by simpa [limb] using eq))
  · rcases e.2 with p|p
    · exact .inl (.tree i k x y p)
    · exact .inr (.tree i k y x p)

private theorem held_x (a : A i ∈ S) (h : k.val < 32) (hx : (r).x ∈ slice S i k) :
    held hc S i k (r).x := by
  obtain ⟨x,e,hx⟩ := slot_of_mem hx
  exact ⟨x,e,.step (.a i a) ⟨by simp [layout, A, limb], .inl (.entrance i k x h e)⟩ hx⟩

private theorem held_full (intact' : intact c S i k) {z : ℕ} (hz : z ∈ slice S i k)
    (p : held hc S i k z) {x : ℕ} (hx : x ∈ slice S i k) :
    held hc S i k x := by
  have hh := label_cases c i
  have hq := valid_index hh k
  have full : ∀ v, v ∈ slice S i k ↔ v < (r).n := by
    intro v
    rw [show slice S i k = Tree.full r from intact', Tree.full, Finset.mem_range]
  have via_root : ∀ v, v ∈ slice S i k → (held hc S i k 0 ↔ held hc S i k v) := by
    intro v hv
    have path := root_reachable hh hq ((full v).mp hv)
    clear hv
    induction path with
    | refl => exact Iff.rfl
    | @tail u v _ link ih =>
      obtain ⟨lt,hi,_⟩ := edge_spec hh hq link
      have adj : (Tree.graph r).Adj u v := ⟨lt.ne, .inl link⟩
      exact ih.trans ⟨fun t => held_step t adj ((full v).mpr hi),
        fun t => held_step t adj.symm ((full u).mpr (lt.trans hi))⟩
  exact (via_root x hx).mp ((via_root z hz).mpr p)

private theorem held_damage (a : A i ∈ S) (h : k.val < 32)
    (fam : Tree.Family r (slice S i k)) {x : ℕ} (hx : x ∈ slice S i k) :
    held hc S i k x := by
  have comp : ∃ d, Tree.IsComponent r d (slice S i k) := by
    cases fam with
    | firstEdge _ h => exact ⟨_,h⟩
    | firstMark _ h => exact ⟨_,h⟩
    | next _ _ _ h => exact ⟨_,h⟩
  obtain ⟨d,root,mem⟩ := comp
  have path := (mem x).mp hx
  clear hx
  induction path with
  | root => exact held_x a h ((mem _).mpr (.root root))
  | step path e hv ih => exact held_step ih e ((mem _).mpr (.step path e hv))

private theorem x_in_full (c : Fin D.n → Bool) (i : Fin D.n) (k : Fin 38) :
    (copy (lab c i) k).x ∈ Tree.full (copy (lab c i) k) := by
  have hh := label_cases c i
  exact Finset.mem_range.mpr (mark_spec hh (valid_index hh k) (.inl rfl)).1

private theorem shared_y {h : ℕ} (hh : h = 4 ∨ h = 8) (k : Fin 38)
    (hk : 24 ≤ k.val) (le : k.val < 32) :
    ∃ y : ℕ, some y ∈ (copy h k).ys := by
  have p : ∀ q : Fin 4, ∃ t : Fin 43, some t.val ∈ (row h q.val).ys := by
    rcases hh with rfl | rfl <;> decide +kernel
  have v : index h k < 4 := by
    rw [index, if_neg (by omega), if_pos le]
    omega
  obtain ⟨t,ht⟩ := p ⟨_,v⟩
  exact ⟨t.val,ht⟩

private theorem held_exit (b : B i ∈ S) (hk : 24 ≤ k.val)
    (hi : intact c S i k) {x : ℕ} (hx : x ∈ slice S i k) : held hc S i k x := by
  have start : ∃ t : Fin 43, limb i k t ∈ S ∧ Wire D c (B i) (limb i k t) := by
    by_cases le : k.val < 32
    · have hh := label_cases c i
      obtain ⟨y,hy⟩ := shared_y hh k hk le
      have mem : y ∈ slice S i k := by
        rw [show slice S i k = Tree.full r from hi]
        exact Finset.mem_range.mpr (mark_spec hh (valid_index hh k) (.inr hy)).1
      obtain ⟨t,rfl,ht⟩ := slot_of_mem mem
      exact ⟨t,ht,.exit i k t (.inl ⟨hk,le,hy⟩)⟩
    · have mem : (r).x ∈ slice S i k := by
        rw [show slice S i k = Tree.full r from hi]
        exact x_in_full c i k
      obtain ⟨t,e,ht⟩ := slot_of_mem mem
      exact ⟨t,ht,.exit i k t (.inr ⟨by omega,e⟩)⟩
  obtain ⟨t,ht,e⟩ := start
  have mem : t.val ∈ slice S i k :=
    Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩,rfl⟩
  exact held_full hi mem ⟨t,rfl,.step (.b i b) ⟨by simp [layout, B, limb], .inl e⟩ ht⟩ hx

private theorem limb_attached (rs : regular D c hc S) {v : Fin 43} (hv : limb i k v ∈ S) :
    Attached L S (limb i k v) := by
  have mem : v.val ∈ slice S i k :=
    Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
  have nonempty : slice S i k ≠ ∅ := Finset.ne_empty_of_mem mem
  have p : held hc S i k v.val := by
    have s := rs.2.2 i
    unfold site at s
    split at s
    · rename_i a
      have ent (le : k.val < 32) (hi : intact c S i k) : held hc S i k v.val := by
        have hx : (r).x ∈ slice S i k := by
          rw [show slice S i k = Tree.full r from hi]
          exact x_in_full c i k
        exact held_full hi hx (held_x a le hx) mem
      split at s
      · rename_i b
        by_cases le : k.val < 32
        · exact ent le (s k)
        · exact held_exit b (by omega) (s k) mem
      · have le : k.val < 32 := Nat.lt_of_not_ge (fun gt => nonempty (s.1 k gt))
        by_cases hi : intact c S i k
        · exact ent le hi
        · exact held_damage a le ((s.2.1 k ⟨le,hi⟩).resolve_left nonempty) mem
    · split at s
      · rename_i b
        specialize s k
        split at s
        · rename_i hk
          exact held_exit b hk s mem
        · exact (nonempty s).elim
      · exact (nonempty (s k)).elim
  obtain ⟨w,e,hw⟩ := p
  exact (Fin.ext e : w = v) ▸ hw

/-- Every survivor in a regular position can reach a post. -/
theorem regular_attached (rs : regular D c hc S) :
    attached L S = S := by
  ext v
  rw [mem_attached]
  refine ⟨Attached.mem, ?_⟩
  intro h
  rcases v with i | i | ⟨i,k,w⟩
  · exact .a i h
  · exact .b i h
  · exact limb_attached rs (i := i) (k := k) (v := w) h

/-- Any decomposition meeting the rules has the same core. -/
theorem recover_core {C T : Finset (Vertex D.n)} (rs : regular D c hc C)
    (sep : (L).Separate C T) : attached L (C ∪ T) = C := by
  refine Finset.Subset.antisymm (attached_subset_of_separate sep) ?_
  intro x hx
  rw [← regular_attached rs] at hx
  exact mem_attached.mpr ((mem_attached.mp hx).mono Finset.subset_union_left)

/-- Regularity after detachment is a predicate of one canonical subset. -/
theorem after_iff :
    (L).After (regular D c hc) S ↔ regular D c hc (attached L S) := by
  constructor
  · rintro ⟨C,T,h,sep,rfl⟩
    rwa [recover_core h sep]
  · intro h
    refine ⟨_,_,h,separate_attached L S,?_⟩
    ext x
    rw [Finset.mem_union, Finset.mem_sdiff, mem_attached]
    exact ⟨fun hx => or_iff_not_imp_left.mpr (fun q => ⟨hx,q⟩),
      fun t => t.elim Attached.mem And.left⟩

end Physical
end PAK.Core
