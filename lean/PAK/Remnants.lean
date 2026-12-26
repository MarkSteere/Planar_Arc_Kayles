import PAK.Static

/-! Induction over the paper's least closed family, rather than over a fixed
number of moves. A remnant key must have both a checked score and the tag.
The tag on a key with an unsuccessful lookup would not suffice. -/
namespace PAK.Tree
open Data Lax783278.ArcKayles
variable {r : Row} {c : Cert} {h q s : ℕ} {d : Finset ℕ} {e : Cut}

structure Node (r : Row) (c : Cert) (s : ℕ) : Prop where
  inside : bits s ⊆ full r
  rooted : Rooted r c.up c.rank (bits s)
  ok : c.t.score s < 16
  tag : c.t.tag s = true

def Seen (r : Row) (c : Cert) (d : Finset ℕ) : Prop :=
  ∃ s, d = bits s ∧ Node r c s

theorem retain (a : Oriented r c e) (sub : bits s ⊆ full r)
    (rt : Rooted r c.up c.rank (bits s)) (small : sum c.t s e.ps < 16)
    (kept : keep c.t s r.x e = true) (hc : IsComponent r (bits s \ bits e.mask) d) :
    Seen r c d := by
  have hx := Finset.mem_sdiff.mp hc.1
  obtain ⟨alive,rt'⟩ := a.2 hx.2
  have notHit : e.mask.testBit r.x = false := by
    by_contra! bad
    exact hx.2 (mem_bits.mpr ⟨(mem_bits.mp hx.1).1, by simpa using bad⟩)
  have tag : c.t.tag (s &&& e.ps.headD 0) = true := by
    simpa only [keep, notHit, Bool.false_or, retained] using kept
  have union : bits s ∩ covered e.ps = bits s \ bits e.mask := by
    rw [a.1.1, leftover sub]
  have split := a.1.2
  cases list : e.ps with
  | nil =>
    rw [list, covered] at union
    have := hc.1
    rw [← union] at this
    simp at this
  | cons p ps =>
    rw [list, List.headD_cons] at alive rt' tag
    rw [list, covered] at union
    rw [list, Split] at split
    have inc : bits s ∩ bits p ⊆ bits s \ bits e.mask := by
      rw [← union]
      exact Finset.inter_subset_inter (Finset.Subset.refl _) Finset.subset_union_left
    have sep : ∀ i ∈ bits s ∩ bits p, ∀ j ∈ bits s \ bits e.mask,
        (graph r).Adj i j → j ∈ bits s ∩ bits p := by
      intro i hi j hj edge
      rw [← union] at hj
      obtain ⟨js,jt⟩ := Finset.mem_inter.mp hj
      rcases Finset.mem_union.mp jt with jp | jp
      · exact Finset.mem_inter.mpr ⟨js,jp⟩
      · exact (split.2.1 i (Finset.mem_inter.mp hi).2 j jp edge).elim
    have eq := root_component (root_inter rt rt') (Finset.mem_inter.mpr ⟨hx.1,alive⟩) inc sep hc
    refine ⟨s &&& p, eq.trans (bits_and s p).symm, ?_, ?_, ?_, tag⟩
    · rw [bits_and]
      exact Finset.inter_subset_left.trans sub
    · rw [bits_and]
      exact root_inter rt rt'
    · exact sum_lt _ _ _ small p (by simp [list])

theorem checked_top (a : Checked r c h q) : bits (top r) ⊆ full r := by
  rw [bits_top a.size]

theorem rooted_top (a : Checked r c h q) : Rooted r c.up c.rank (bits (top r)) := by
  rw [bits_top a.size]; exact a.root

theorem first_edge (a : Checked r c h q) {u v : ℕ}
    (he : (u,v) ∈ moves (graph r) (full r))
    (hc : IsComponent r (remove (full r) u v) d) : Seen r c d := by
  rw [← bits_top a.size] at he hc
  obtain ⟨e,mem,live,mask⟩ := from_move a.base.edges he
  have lt := ((mex_spec (menu_ok a.base a.small)).1 e mem live).1
  obtain ⟨oriented,kept,_⟩ := a.edges e mem
  apply retain oriented (checked_top a) (rooted_top a) lt kept
  rwa [mask, pair]

theorem first_mark (a : Checked r c h q) (ny : r.ys.length ≤ 4) {y : ℕ}
    (hy : some y ∈ r.ys) (hc : IsComponent r ((full r).erase y) d) :
    Seen r c d := by
  obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hy
  have idx : r.ys[j]? = some (some y) := by rw [List.getElem?_eq_getElem hj, eq]
  obtain ⟨e,_,mask,_,orientation,_,kept,lt,_⟩ := a.marks ⟨j,hj.trans_le ny⟩ y idx
  apply retain orientation (checked_top a) (rooted_top a) lt kept
  rwa [mask, single, bits_top a.size]

theorem node_info (a : Checked r c h q) (n : Node r c s) :
    sum c.t s c.root.ps < 16 ∧ (c.t.score s ^^^ sum c.t s c.root.ps ≠ h) ∧
    ∀ e ∈ c.edges, close c.t s r.x (c.t.score s) e = true := by
  have info := (Bool.and_eq_true _ _ |>.mp (cell_sound a.base.positive a.base.cells n.ok)).2
  simp only [n.tag, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, List.all_eq_true] at info
  exact ⟨info.1.1,info.1.2,info.2⟩

theorem next_remnant (a : Checked r c h q) {D : Finset ℕ} {u v : ℕ}
    (prior : Seen r c D) (he : (u,v) ∈ moves (graph r) D)
    (low : sg r D ^^^ sg r (remove D u v) < 4)
    (hc : IsComponent r (remove D u v) d) : Seen r c d := by
  obtain ⟨s,rfl,n⟩ := prior
  obtain ⟨e,mem,live,mask⟩ := from_move a.base.edges he
  have lt := ((mex_spec (menu_ok a.base n.ok)).1 e mem live).1
  have eq := sum_value a.base n.inside (a.base.plans e mem) lt
  rw [mask, pair] at eq
  rw [eq, score_value a.base n.inside n.ok] at low
  have kept := (node_info a n).2.2 e mem
  simp only [close, live, beq_self_eq_true, Bool.not_true, Bool.false_or,
    decide_eq_false (Nat.not_le.mpr low)] at kept
  apply retain (a.edges e mem).1 n.inside n.rooted lt kept
  rwa [mask, pair]

/-- The seeds and every further application of the low-offset rule are covered. -/
theorem family_seen (a : Checked r c h q) (ny : r.ys.length ≤ 4) (hd : Family r d) :
    Seen r c d := by
  induction hd with
  | firstEdge e hc => exact first_edge a e hc
  | firstMark hy hc => exact first_mark a ny hy hc
  | next _ he lo hc ih => exact next_remnant a ih he lo hc

/-- Explicit list read from the tagged table slots. -/
def listed (t : Tab) : List (Finset ℕ) :=
  (((List.range t.n).filter fun i => t.read i &&& 16 != 0).map fun i =>
    bits (t.read i >>> 5))

theorem seen_listed (a : Checked r c h q) (hd : Seen r c d) : d ∈ listed c.t := by
  obtain ⟨s, rfl, n⟩ := hd
  refine List.mem_map.mpr ⟨c.t.pos s, List.mem_filter.mpr
    ⟨List.mem_range.mpr (Nat.mod_lt _ a.base.positive), n.tag⟩, ?_⟩
  have hv := n.ok
  unfold Tab.score at hv
  dsimp only at hv
  split at hv
  · rename_i eq
    exact congrArg bits (beq_iff_eq.mp eq)
  · exact (Nat.lt_irrefl _ hv).elim

end PAK.Tree
