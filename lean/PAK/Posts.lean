import Lax366914.Geography
import Lax366914Proofs.SG

/-!
# Restricted play on surviving posts

Planar Bipartite Arc Kayles, version 2.1.1, page 6. Both post sets
are indexed by vertices of the source. A restricted move removes the
exit of the tail and the entrance of the head. All moves keep their
directed edge labels, so we can compare the entire game tree.

The branch lemmas, depth argument, option bound and Geography
win/value proof use or adapt parts of the Planar Node Kayles proof
(Lax366914Proofs.Restriction and Lax366914Proofs.Winner, Apache 2.0).
The post dynamics and their correspondence with Geography are new here.
-/

namespace PAK.Posts

open Lax366914.Geography Lax366914Proofs
open Lax783278.Grundy (mex)
open scoped Classical

variable (G : Input)

def Unique {n : ℕ} (A B : Finset (Fin n)) : Prop :=
  ∀ u ∈ B, u ∉ A → ∀ v ∈ B, v ∉ A → u = v

/-- Moves from a site with exit alone to a site with both posts. -/
noncomputable def choices (A B : Finset (Fin G.n)) : Finset (Edge G.n) :=
  Finset.univ.filter fun e =>
    e.1 ∈ B ∧ e.1 ∉ A ∧ e.2 ∈ B ∧ e.2 ∈ A ∧ G.arc e.1 e.2

theorem mem_choices {A B : Finset (Fin G.n)} {e : Edge G.n} :
    e ∈ choices G A B ↔
      e.1 ∈ B ∧ e.1 ∉ A ∧ e.2 ∈ B ∧ e.2 ∈ A ∧ G.arc e.1 e.2 := by
  simp [choices]

/-- A restricted move transfers the sole exit-only site to its head. -/
theorem token_after {A B : Finset (Fin G.n)} {e : Edge G.n}
    (hu : Unique A B) (he : e ∈ choices G A B) (v : Fin G.n) :
    v ∈ B.erase e.1 ∧ v ∉ A.erase e.2 ↔ v = e.2 := by
  obtain ⟨ht, ha, hh, hb, _⟩ := (mem_choices G).mp he
  have hdiff : e.2 ≠ e.1 := fun h => ha (h ▸ hb)
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨hn, hv⟩ := Finset.mem_erase.mp hx
    by_contra hne
    exact hn (hu v hv (fun h => hy (Finset.mem_erase.mpr ⟨hne, h⟩)) e.1 ht ha)
  · rintro rfl
    exact ⟨Finset.mem_erase.mpr ⟨hdiff, hh⟩, Finset.notMem_erase _ _⟩

theorem preserves {A B : Finset (Fin G.n)} {e : Edge G.n}
    (hu : Unique A B) (he : e ∈ choices G A B) :
    Unique (A.erase e.2) (B.erase e.1) := by
  intro u hu₁ hu₂ v hv₁ hv₂
  exact ((token_after G hu he u).mp ⟨hu₁, hu₂⟩).trans
    ((token_after G hu he v).mp ⟨hv₁, hv₂⟩).symm

noncomputable def branches : ℕ → Finset (Fin G.n) → Finset (Fin G.n) → Tree G.n
  | 0, _, _ => .leaf
  | r + 1, A, B =>
      Tree.branch (choices G A B) fun e => branches r (A.erase e.2) (B.erase e.1)

/-- Every move permanently removes an exit, so n rounds suffice. -/
noncomputable def game (A B : Finset (Fin G.n)) : Tree G.n :=
  branches G G.n A B

noncomputable def g (A B : Finset (Fin G.n)) : ℕ :=
  Tree.value (game G A B)

private lemma branch_congr {n : ℕ} {M N : Finset (Edge n)} {f h : Edge n → Tree n}
    (he : M = N) (hchild : ∀ e ∈ M, f e = h e) :
    Tree.branch M f = Tree.branch N h := by
  subst N
  unfold Tree.branch
  split
  · rfl
  · exact congrArg (Tree.node M) (funext fun e => funext fun hm => hchild e hm)

lemma value_branch {n : ℕ} (M : Finset (Edge n)) (f : Edge n → Tree n) :
    Tree.value (Tree.branch M f) = mex (M.image fun e => Tree.value (f e)) := by
  unfold Tree.branch
  split
  next he =>
    subst M
    rw [Finset.image_empty]
    change 0 = sInf {m : ℕ | m ∉ (∅ : Finset ℕ)}
    symm
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le
    exact Finset.notMem_empty 0
  next =>
    change mex (M.attach.image fun e => Tree.value (f e.val)) = _
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_attach, true_and]
    exact ⟨fun ⟨e, h⟩ => ⟨e.val, e.property, h⟩, fun ⟨e, he, h⟩ => ⟨⟨e, he⟩, h⟩⟩

private theorem stable (r : ℕ) (A B : Finset (Fin G.n)) (hb : B.card ≤ r) :
    branches G (r+1) A B = branches G r A B := by
  induction r generalizing A B with
  | zero =>
    have hB := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hb)
    subst B
    simp [branches, choices, Tree.branch]
  | succ r ih =>
    rw [branches, branches]
    apply branch_congr rfl
    intro e he
    exact ih _ _ (Nat.le_of_lt_succ
      (lt_of_lt_of_le (Finset.card_erase_lt_of_mem ((mem_choices G).mp he).1) hb))

theorem game_eq_branch (A B : Finset (Fin G.n)) :
    game G A B = Tree.branch (choices G A B) fun e =>
      game G (A.erase e.2) (B.erase e.1) := by
  have hb : B.card ≤ G.n := by simpa using Finset.card_le_univ B
  exact (stable G G.n A B hb).symm.trans (by rw [branches]; rfl)

theorem g_eq_mex (A B : Finset (Fin G.n)) :
    g G A B = mex ((choices G A B).image fun e =>
      g G (A.erase e.2) (B.erase e.1)) := by
  unfold g
  rw [game_eq_branch, value_branch]

theorem g_ne {A B : Finset (Fin G.n)} {e : Edge G.n} (he : e ∈ choices G A B) :
    g G (A.erase e.2) (B.erase e.1) ≠ g G A B := by
  rw [g_eq_mex G A B]
  intro h
  exact SG.mex_not_mem ((choices G A B).image fun f => g G (A.erase f.2) (B.erase f.1))
    (Finset.mem_image.mpr ⟨e, he, h⟩)

theorem reachable {A B : Finset (Fin G.n)} {k : ℕ} (hk : k < g G A B) :
    ∃ e ∈ choices G A B, g G (A.erase e.2) (B.erase e.1) = k := by
  rw [g_eq_mex] at hk
  exact Finset.mem_image.mp (SG.mem_of_lt_mex hk)

theorem g_zero {A B : Finset (Fin G.n)} (h : B ⊆ A) : g G A B = 0 := by
  by_contra hn
  obtain ⟨e, he, _⟩ := reachable G (Nat.pos_of_ne_zero hn)
  have he' := (mem_choices G).mp he
  exact he'.2.1 (h he'.1)

theorem bound {A B : Finset (Fin G.n)} (hu : Unique A B)
    (hd : ∀ v, outdegree G v ≤ 2) : g G A B ≤ 2 := by
  rw [g_eq_mex]
  refine (SG.mex_le_card _).trans (Finset.card_image_le.trans ?_)
  by_cases hempty : choices G A B = ∅
  · simp [hempty]
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have tail (f z : Edge G.n) (hf : f ∈ choices G A B) (hz : z ∈ choices G A B) :
      f.1 = z.1 :=
    hu _ ((mem_choices G).mp hf).1 ((mem_choices G).mp hf).2.1
      _ ((mem_choices G).mp hz).1 ((mem_choices G).mp hz).2.1
  refine le_trans ?_ (hd e.1)
  unfold outdegree
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro f hf
    have ha := ((mem_choices G).mp hf).2.2.2.2
    rw [tail f e hf he] at ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  · intro f hf z hz eq
    exact Prod.ext (tail f z hf hz) eq

/-- Only entrances whose exits still survive affect restricted play. -/
theorem game_congr {A A' B : Finset (Fin G.n)}
    (ha : ∀ v ∈ B, v ∈ A ↔ v ∈ A') : game G A B = game G A' B := by
  unfold game
  suffices ∀ r : ℕ, branches G r A B = branches G r A' B from this G.n
  intro r
  induction r generalizing A A' B with
  | zero => rfl
  | succ r ih =>
    rw [branches, branches]
    apply branch_congr
    · ext e
      rw [mem_choices, mem_choices]
      by_cases h₁ : e.1 ∈ B
      · by_cases h₂ : e.2 ∈ B
        · rw [ha e.1 h₁, ha e.2 h₂]
        · simp [h₂]
      · simp [h₁]
    · intro e _
      apply ih
      intro v hv
      rw [Finset.mem_erase, Finset.mem_erase, ha _ (Finset.mem_erase.mp hv).2]

theorem g_erase_entrance {A B : Finset (Fin G.n)} {v : Fin G.n} (h : v ∉ B) :
    g G (A.erase v) B = g G A B := by
  apply congrArg Tree.value
  apply game_congr
  intro w hw
  have hne : w ≠ v := fun he => h (he ▸ hw)
  simp [hne]

/-- At the token, the exit alone survives. Precisely the unvisited
vertices have both posts. This identifies the available arc labels. -/
theorem route_choices {v : Fin G.n} {seen : Finset (Fin G.n)} (hv : v ∈ seen) :
    choices G seenᶜ (insert v seenᶜ) = moves G v seen := by
  ext e
  simp only [mem_choices, Finset.mem_insert, Finset.mem_compl, not_not,
    moves, Finset.mem_filter, Finset.mem_univ, true_and]
  grind only

/-- Every starting history of Geography gives the same labeled tree,
for each search depth, on the corresponding post sets. -/
theorem route_tree (r : ℕ) {v : Fin G.n} {seen : Finset (Fin G.n)} (hv : v ∈ seen) :
    branches G r seenᶜ (insert v seenᶜ) = treeAfter G r v seen := by
  induction r generalizing seen v with
  | zero => rfl
  | succ r ih =>
    rw [branches, treeAfter, route_choices G hv]
    apply branch_congr rfl
    intro e he
    obtain ⟨ht, _, hfresh⟩ := (Finset.mem_filter.mp he).2
    have ha : seenᶜ.erase e.2 = (insert e.2 seen)ᶜ := by
      ext x
      simp
    have hb : (insert v seenᶜ).erase e.1 = insert e.2 (insert e.2 seen)ᶜ := by
      rw [ht, Finset.erase_insert (by simpa using hv), ← ha,
          Finset.insert_erase (by simpa using hfresh)]
    rw [ha, hb]
    exact ih (Finset.mem_insert_self _ _)

/-- The initial restricted game tree agrees with Geography without any
degree, planarity or connectivity assumptions. -/
theorem game_tree :
    game G (Finset.univ.erase G.start) Finset.univ = tree G := by
  have ha : ({G.start} : Finset (Fin G.n))ᶜ = Finset.univ.erase G.start := by
    ext u
    simp
  have ht := route_tree G G.n (Finset.mem_singleton_self G.start)
  rw [ha, Finset.insert_erase (Finset.mem_univ _)] at ht
  exact ht

theorem initial : g G (Finset.univ.erase G.start) Finset.univ = value G :=
  congrArg Tree.value (game_tree G)

theorem geography_win_after (r : ℕ) (v : Fin G.n) (seen : Finset (Fin G.n)) :
    WinningAfter G r v seen ↔ Tree.value (treeAfter G r v seen) ≠ 0 := by
  induction r generalizing v seen with
  | zero =>
    change False ↔ (0 : ℕ) ≠ 0
    simp
  | succ r ih =>
    rw [WinningAfter, treeAfter, value_branch, SG.mex_ne_zero_iff, Finset.mem_image]
    simp only [ih, ne_eq, not_not]

theorem winning_iff :
    Winning G ↔ g G (Finset.univ.erase G.start) Finset.univ ≠ 0 := by
  rw [initial]
  exact geography_win_after G G.n G.start {G.start}

end PAK.Posts
