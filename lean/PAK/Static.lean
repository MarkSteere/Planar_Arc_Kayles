import PAK.Checks

/-! Convert the checked auxiliary data into the hypotheses for the tree lemma.
The proofs treat every field of a certificate as untrusted input. -/
namespace PAK.Tree
open Data
variable {c : Cert} {h q : ℕ} {r : Row} {e : Cut}

def Oriented (r : Row) (c : Cert) (e : Cut) : Prop :=
  Plan r e ∧ (r.x ∉ bits e.mask →
    r.x ∈ bits (e.ps.headD 0) ∧ Rooted r c.up c.rank (bits (e.ps.headD 0)))

theorem oriented_sound (hx : r.x < 43) (ok : rootedCut r c e = true) : Oriented r c e := by
  simp only [rootedCut, Bool.and_eq_true, Bool.or_eq_true] at ok
  refine ⟨parts_sound ok.1, fun absent => ?_⟩
  rcases ok.2 with bad | good
  · exact (absent (mem_bits.mpr ⟨hx, bad⟩)).elim
  · exact ⟨mem_bits.mpr ⟨hx, good.1⟩, root_sound good.2⟩

def MarkInfo (r : Row) (c : Cert) (h q : ℕ) (j : Fin 4) (y : ℕ) : Prop :=
  ∃ e f : Cut, e.mask = 2^y ∧ f.mask = (2^r.x ||| 2^y) ∧
    Oriented r c e ∧ Plan r f ∧ keep c.t (top r) r.x e = true ∧
    sum c.t (top r) e.ps < 16 ∧ sum c.t (top r) f.ps < 16 ∧
    Exits.table h ⟨q % 4, Nat.mod_lt _ (by decide)⟩ j =
      some ((12 ^^^ h) ^^^ sum c.t (top r) e.ps) ∧
    (12 ^^^ h) ^^^ sum c.t (top r) f.ps = j.val

theorem mark_info {j : Fin 4} {y : ℕ} (hx : r.x < 43)
    (ok : markOK r c h q j = true) (hm : r.ys[j.val]? = some (some y)) :
    MarkInfo r c h q j y := by
  unfold markOK at ok
  rw [hm] at ok
  cases he : c.marks[j.val]? with
  | none => simp [he] at ok
  | some v =>
    cases v with
    | none => simp [he] at ok
    | some pair =>
      obtain ⟨e,f⟩ := pair
      simp only [he, markPair, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,d⟩,g⟩,i⟩,k⟩,l⟩,m⟩,n⟩ := ok
      exact ⟨e,f,a,b,oriented_sound hx d,parts_sound g,i,k,l,m,n⟩

structure Checked (r : Row) (c : Cert) (h q : ℕ) : Prop where
  base : Verified r c h
  size : r.n ≤ 43
  root : Rooted r c.up c.rank (full r)
  score : c.t.score (top r) = 12 ^^^ h
  small : c.t.score (top r) < 16
  rm : c.root.mask = 2^r.x
  rp : Plan r c.root
  rs : sum c.t (top r) c.root.ps < 16
  rx : (12 ^^^ h) ^^^ sum c.t (top r) c.root.ps = q
  edges : ∀ e ∈ c.edges, Oriented r c e ∧ keep c.t (top r) r.x e = true ∧
    Exits.U h ((12 ^^^ h) ^^^ sum c.t (top r) e.ps)
  marks : ∀ (j : Fin 4) y, r.ys[j.val]? = some (some y) → MarkInfo r c h q j y

theorem checked (hh : h = 4 ∨ h = 8) (hq : q < 16 ∧ q / 4 ≠ h / 4)
    (ok : validate (row h q) c h q = true)
    (all : Cells c (row h q).x h 0 c.t.n) : Checked (row h q) c h q := by
  have size := (row_spec hh hq).1
  have hx := (mark_spec hh hq (v := (row h q).x) (.inl rfl)).1.trans_le size
  simp only [validate, edgeOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_finRange, forall_const] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨pos, me⟩,root⟩,v⟩,mask⟩,plan⟩,lt⟩,eq⟩,edges⟩,marks⟩ := ok
  refine ⟨⟨pos, all, edge_check hh hq me, fun e he =>
      (oriented_sound hx (edges e he).1.1).1⟩, size, ?_, v, ?_, mask, parts_sound plan,
    lt, eq, fun e he => ⟨oriented_sound hx (edges e he).1.1, (edges e he).1.2, (edges e he).2⟩,
    fun j y => mark_info hx (marks j)⟩
  · have z := root_sound root
    rwa [bits_top size] at z
  · rw [v]; rcases hh with rfl | rfl <;> decide

end PAK.Tree
