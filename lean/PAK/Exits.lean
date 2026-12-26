import Lax783278.Grundy
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Sum

/-!
# Exit spokes in Planar Bipartite Arc Kayles v2.1.1, pages 4, 5 and 8

The input to this part of the proof is the printed table of single-mark
offsets. Its identification with the values of the 24 actual trees is
a separate obligation. All finite checks below use kernel reduction.
-/

namespace PAK.Exits

open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

/-- High offsets outside the four-element block of the site label. -/
abbrev U (h t : ℕ) : Prop := 4 ≤ t ∧ t < 16 ∧ t / 4 ≠ h / 4

/-- Private exit copies, indexed by occurrence so equal entries remain distinct. -/
def J (h : ℕ) : Fin 6 → ℕ :=
  if h = 4 then ![3, 9, 11, 11, 14, 15]
  else ![3, 12, 12, 14, 15, 15]

/-- Rows are shared tree indices q. Columns are exit marks j.
A missing mark has no offset. -/
def table (h : ℕ) : Fin 4 → Fin 4 → Option ℕ :=
  if h = 4 then
    ![![some 8, some 9, some 12, none],
      ![some 10, some 14, none, some 12],
      ![some 15, none, some 8, some 13],
      ![none, some 13, some 8, some 10]]
  else
    ![![some 14, some 7, some 6, none],
      ![some 13, some 7, none, some 5],
      ![some 4, none, some 6, some 13],
      ![none, some 5, some 4, some 5]]

def privateCopies (h t : ℕ) : Finset (Fin 6) :=
  Finset.univ.filter fun i => J h i = t

/-- Both physical copies, and multiple occurrences in one row, count only once. -/
def sharedIndices (h t : ℕ) : Finset (Fin 4) :=
  Finset.univ.filter fun q => ∃ j, table h q j = some t

variable {h t : ℕ}

/-- Page 5, the lower bound on p_h(t) + r_h(t). -/
theorem count (hh : h = 4 ∨ h = 8) (ht : U h t) :
    2 ≤ (privateCopies h t).card + (sharedIndices h t).card := by
  have all : ∀ k : Fin 16, U h k →
      2 ≤ (privateCopies h k).card + (sharedIndices h k).card := by
    rcases hh with rfl | rfl <;> decide +kernel
  exact all ⟨t, ht.2.1⟩ ht

/-- A private occurrence or an entire shared row can be unavailable. -/
abbrev Source := Fin 6 ⊕ Fin 4

theorem avoid (hh : h = 4 ∨ h = 8) (ht : U h t) (bad : Option Source) :
    (∃ i, some (.inl i) ≠ bad ∧ J h i = t) ∨
    (∃ q j, some (.inr q) ≠ bad ∧ table h q j = some t) := by
  have hc : 1 < ((privateCopies h t).disjSum (sharedIndices h t)).card := by
    rw [Finset.card_disjSum]
    exact count hh ht
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
  have existsGood : ∃ c ∈ (privateCopies h t).disjSum (sharedIndices h t), some c ≠ bad := by
    by_cases eq : some a = bad
    · exact ⟨b, hb, fun e => hab (Option.some.inj (eq.trans e.symm))⟩
    · exact ⟨a, ha, eq⟩
  obtain ⟨i | q, hc', good⟩ := existsGood
  · exact .inl ⟨i, good, (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hc')).2⟩
  · obtain ⟨j, hj⟩ := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hc')).2
    exact .inr ⟨q, j, good, hj⟩

/-- At a shared entrance the only absent reply is the one with index q XOR 3. -/
theorem missing (hh : h = 4 ∨ h = 8) (q j : Fin 4) :
    table h q j = none ↔ j.val = q.val ^^^ 3 := by
  revert q j
  rcases hh with rfl | rfl <;> decide +kernel

/-- If y_j exists it gives the same-copy joint reply by the tree lemma.
Otherwise private occurrence 0 supplies precisely the complementary offset. -/
theorem jointChoice (hh : h = 4 ∨ h = 8) (q j : Fin 4) :
    (∃ d, table h q j = some d) ∨
    (table h q j = none ∧ q.val ^^^ J h 0 = j.val) := by
  cases e : table h q j with
  | some d => exact .inl ⟨d, rfl⟩
  | none =>
    have hj : J h 0 = 3 := by rcases hh with rfl | rfl <;> rfl
    exact .inr ⟨rfl, hj.symm ▸ ((missing hh q j).mp e).symm⟩

/-- The extra offset 3 occurs precisely at the first private copy. -/
theorem private_spec (hh : h = 4 ∨ h = 8) (i : Fin 6) :
    (J h i = 3 ↔ i = 0) ∧ (J h i = 3 ∨ U h (J h i)) := by
  revert i
  rcases hh with rfl | rfl <;> decide +kernel

theorem shared_spec (hh : h = 4 ∨ h = 8) {q j : Fin 4}
    (he : table h q j = some t) : U h t := by
  have ok : ∀ a b : Fin 4, U h ((table h a b).getD (12 ^^^ h)) := by
    rcases hh with rfl | rfl <;> decide +kernel
  specialize ok q j
  rw [he] at ok
  exact ok

/-- The available offsets at an intact exit are exactly U_h plus 3. -/
theorem offsets (hh : h = 4 ∨ h = 8) :
    ((∃ i, J h i = t) ∨ (∃ q j, table h q j = some t)) ↔ t = 3 ∨ U h t := by
  constructor
  · rintro (⟨i, rfl⟩ | ⟨q, j, he⟩)
    · exact (private_spec hh i).2
    · exact .inr (shared_spec hh he)
  · rintro (rfl | ht)
    · exact .inl ⟨0, (private_spec hh 0).1.mpr rfl⟩
    rcases avoid hh ht none with ⟨i, _, he⟩ | ⟨q, j, _, he⟩
    · exact .inl ⟨i, he⟩
    · exact .inr ⟨q, j, he⟩

/-- The direct exit moves at AB and B cannot cancel all three terms.
For B the tighter bound of two on the old restricted value is needed. -/
theorem exit_change (hh : h = 4 ∨ h = 8) (ht : t = 3 ∨ U h t) :
    (∀ l : ℕ, l < 4 → t ^^^ h ^^^ l ≠ 0) ∧ (∀ g : ℕ, g ≤ 2 → t ^^^ g ≠ 0) := by
  have ok : ∀ d : Fin 16, d.val = 3 ∨ U h d →
      (∀ l : Fin 4, d.val ^^^ h ^^^ l.val ≠ 0) ∧ (∀ g : Fin 3, d.val ^^^ g.val ≠ 0) := by
    rcases hh with rfl | rfl <;> decide +kernel
  obtain ⟨ab, b⟩ := ok ⟨t, ht.elim (fun e => by omega) (fun u => u.2.1)⟩ ht
  exact ⟨fun l hl => ab ⟨l, hl⟩, fun g hg => b ⟨g, by omega⟩⟩

/-- Both offsets requested after an internal tree attack remain available.
The first is needed at B, the second at AB. -/
theorem high_reply (hh : h = 4 ∨ h = 8) (ht : U h t) {l : ℕ} (hl : l < 4) :
    U h (t ^^^ l) ∧ U h (t ^^^ h ^^^ l) := by
  have ok : ∀ d : Fin 16, ∀ e : Fin 4, U h d →
      U h (d.val ^^^ e.val) ∧ U h (d.val ^^^ h ^^^ e.val) := by
    rcases hh with rfl | rfl <;> decide +kernel
  exact ok ⟨t, ht.2.1⟩ ⟨l, hl⟩ ht

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S P : Finset V} {B : V}

/-- Interface to a particular position. P consists of the forest vertices
after an attack. Every unblocked entry must be realized by an adjacent
mark with its stated offset in the whole remaining forest. -/
structure Realizes (G : SimpleGraph V) (P : Finset V) (B : V)
    (h : ℕ) (bad : Option Source) : Prop where
  privateExit : ∀ i, some (.inl i) ≠ bad → ∃ x ∈ P, G.Adj B x ∧
    value G P ^^^ value G (P.erase x) = J h i
  sharedExit : ∀ q j d, some (.inr q) ≠ bad → table h q j = some d →
    ∃ y ∈ P, G.Adj B y ∧ value G P ^^^ value G (P.erase y) = d

/-- A single blocked private copy or shared index cannot spoil a high reply. -/
theorem high_spoke (hh : h = 4 ∨ h = 8) (ht : U h t) {bad : Option Source}
    (hP : P ⊆ S) (hB : B ∈ S) (hr : Realizes G P B h bad) :
    ∃ y ∈ P, (B, y) ∈ moves G S ∧ value G P ^^^ value G (P.erase y) = t := by
  have mark : ∃ y ∈ P, G.Adj B y ∧ value G P ^^^ value G (P.erase y) = t := by
    rcases avoid hh ht bad with ⟨i, ok, rfl⟩ | ⟨q, j, ok, he⟩
    · exact hr.privateExit i ok
    · exact hr.sharedExit q j t ok he
  obtain ⟨y, hy, adj, he⟩ := mark
  exact ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hB, hP hy⟩, adj⟩, he⟩

/-- Combine the attack and reply. The initial forest was P₀ and P remains
after the attack. The change in entrance labels is 0 at B and h at AB. -/
theorem attack_reply (hh : h = 4 ∨ h = 8) {P₀ : Finset V}
    (hd : U h (value G P₀ ^^^ value G P)) {l a : ℕ} (hl : l < 4) (ha : a = 0 ∨ a = h)
    {bad : Option Source} (hP : P ⊆ S) (hB : B ∈ S) (hr : Realizes G P B h bad) :
    ∃ y ∈ P, (B, y) ∈ moves G S ∧
      value G P₀ ^^^ value G (P.erase y) = a ^^^ l := by
  have ht : U h ((value G P₀ ^^^ value G P) ^^^ (a ^^^ l)) := by
    rcases ha with rfl | rfl
    · rw [Nat.zero_xor]
      exact (high_reply hh hd hl).1
    · rw [← Nat.xor_assoc]
      exact (high_reply hh hd hl).2
  obtain ⟨y, hy, legal, he⟩ := high_spoke hh ht hP hB hr
  refine ⟨y, hy, legal, ?_⟩
  calc
    _ = (value G P₀ ^^^ value G P) ^^^ (value G P ^^^ value G (P.erase y)) := by
      rw [Nat.xor_assoc, ← Nat.xor_assoc (value G P), Nat.xor_self, Nat.zero_xor]
    _ = _ := by rw [he, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- The shared-entrance reply from page 8. S is the position after playing Ax.
The first forest P still includes x. A present mark uses its joint offset.
The private exit in occurrence 0 needs only its ordinary offset after x is gone. -/
theorem joint_spoke (hh : h = 4 ∨ h = 8) (q j : Fin 4) {x : V}
    (hP : P.erase x ⊆ S) (hB : B ∈ S)
    (first : value G P ^^^ value G (P.erase x) = q.val)
    (same : ∀ d, table h q j = some d → ∃ y ∈ P.erase x, G.Adj B y ∧
      value G P ^^^ value G ((P.erase x).erase y) = j.val)
    (other : ∃ y ∈ P.erase x, G.Adj B y ∧
      value G (P.erase x) ^^^ value G ((P.erase x).erase y) = J h 0) :
    ∃ y ∈ P.erase x, (B, y) ∈ moves G S ∧
      value G P ^^^ value G ((P.erase x).erase y) = j.val := by
  have mark : ∃ y ∈ P.erase x, G.Adj B y ∧
      value G P ^^^ value G ((P.erase x).erase y) = j.val := by
    rcases jointChoice hh q j with ⟨d, hd⟩ | ⟨_, hq⟩
    · exact same d hd
    obtain ⟨y, hy, adj, he⟩ := other
    refine ⟨y, hy, adj, ?_⟩
    rw [← hq, ← first, ← he, Nat.xor_assoc, ← Nat.xor_assoc (value G (P.erase x)),
      Nat.xor_self, Nat.zero_xor]
  obtain ⟨y, hy, adj, he⟩ := mark
  exact ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hB, hP hy⟩, adj⟩, he⟩

end PAK.Exits
