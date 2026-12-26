import PAK.Check

/-! The cut list indexes undirected edges in ascending child order.
An edge is legal exactly when both endpoint bits are present. -/
namespace PAK.Tree

def edgeMasks (r : Data.Row) : List ℕ :=
  r.parent.zipIdx.map fun p => 2 ^ p.1 ||| 2 ^ (p.2 + 1)

def Covers (r : Data.Row) (c : Cert) : Prop :=
  c.edges.map Cut.mask = edgeMasks r ∧ ∀ u v, r.link u v → u < v ∧ v < 43

private theorem live_pair {s u v : ℕ} :
    s &&& (2^u ||| 2^v) = (2^u ||| 2^v) ↔
    s.testBit u = true ∧ s.testBit v = true := by
  constructor
  · intro h
    have atBit (k : ℕ) := congrArg (fun z : ℕ => z.testBit k) h
    exact ⟨by simpa [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow] using atBit u,
      by simpa [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow] using atBit v⟩
  · rintro ⟨hu, hv⟩
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases a : u = i
    · subst i
      simp [Nat.testBit_and, hu]
    by_cases b : v = i
    · subst i
      simp [Nat.testBit_and, hv]
    simp [Nat.testBit_and, Nat.testBit_or, a, b]

private theorem link_mask {r : Data.Row} {u v : ℕ} (h : r.link u v) :
    (2^u ||| 2^v) ∈ edgeMasks r := by
  obtain ⟨hv, hp⟩ := h
  refine List.mem_map.mpr ⟨(u, v-1), List.mem_zipIdx_iff_getElem?.mpr hp, ?_⟩
  dsimp only
  rw [Nat.sub_add_cancel hv]

theorem from_move {r : Data.Row} {c : Cert} {s u v : ℕ} (cov : Covers r c)
    (he : (u,v) ∈ Lax783278.ArcKayles.moves (graph r) (bits s)) :
    ∃ e ∈ c.edges, s &&& e.mask = e.mask ∧ e.mask = (2^u ||| 2^v) := by
  obtain ⟨hu, hv, adj⟩ := (mem_moves _).mp he
  have hm : (2^u ||| 2^v) ∈ c.edges.map Cut.mask := by
    rw [cov.1]
    rcases adj.2 with h | h
    · exact link_mask h
    · rw [Nat.or_comm]; exact link_mask h
  obtain ⟨e, h, eq⟩ := List.mem_map.mp hm
  refine ⟨e, h, ?_, eq⟩
  rw [eq]
  exact live_pair.mpr ⟨(mem_bits.mp hu).2, (mem_bits.mp hv).2⟩

theorem to_move {r : Data.Row} {c : Cert} {s : ℕ} {e : Cut} (cov : Covers r c)
    (he : e ∈ c.edges) (hm : s &&& e.mask = e.mask) :
    ∃ u v, (u,v) ∈ Lax783278.ArcKayles.moves (graph r) (bits s) ∧
      e.mask = (2^u ||| 2^v) := by
  have hx : e.mask ∈ edgeMasks r := cov.1 ▸ List.mem_map_of_mem (f := Cut.mask) he
  obtain ⟨⟨u, i⟩, hi, eq⟩ := List.mem_map.mp hx
  change (2^u ||| 2^(i+1)) = e.mask at eq
  have p : r.link u (i+1) := ⟨Nat.succ_pos _, List.mem_zipIdx_iff_getElem?.mp hi⟩
  obtain ⟨hu, hv⟩ := cov.2 u (i+1) p
  rw [← eq] at hm
  obtain ⟨a, b⟩ := live_pair.mp hm
  exact ⟨u, i+1, (mem_moves _).mpr ⟨mem_bits.mpr ⟨hu.trans hv, a⟩, mem_bits.mpr ⟨hv, b⟩,
    hu.ne, .inl p⟩, eq.symm⟩

theorem edge_check {h q : ℕ} {c : Cert} (hh : h = 4 ∨ h = 8)
    (hq : q < 16 ∧ q / 4 ≠ h / 4)
    (he : c.edges.map Cut.mask = edgeMasks (Data.row h q)) : Covers (Data.row h q) c := by
  refine ⟨he, fun _ _ p => ?_⟩
  obtain ⟨hu, hv, _⟩ := Data.edge_spec hh hq p
  exact ⟨hu, hv.trans_le (Data.row_spec hh hq).1⟩

end PAK.Tree
