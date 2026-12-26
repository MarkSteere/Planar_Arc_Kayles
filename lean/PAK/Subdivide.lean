import Lax366914.Geography
import Lax366914Proofs.SG

/-!
# Subdividing a directed Geography arc twice

Page 3 of Planar Bipartite Arc Kayles v2.1.1. Old vertices move up by two
places, leaving labels 1 and 0 for the fresh vertices a and b. The proof
works directly with the finite horizons in the Node Kayles source definitions.

The branch-value calculation is adapted from Lax366914Proofs.Restriction.
-/

namespace PAK.Subdivision

open Lax366914.Geography
open Lax366914Proofs.SG (mex_ne_zero_iff mex_le_card mex_eq)
open Lax783278.Grundy (mex)
open scoped Classical

def old {n : ℕ} (x : Fin n) : Fin (n+2) := x.succ.succ
def a (n : ℕ) : Fin (n+2) := (0 : Fin (n+1)).succ
def b (n : ℕ) : Fin (n+2) := 0

/-- Replace u → v by u → a → b → v. All other arcs are unchanged. -/
abbrev splitArc (G : Input) (u v : Fin G.n) : Input where
  n := G.n + 2
  start := old G.start
  arc i j :=
    (∃ x y, G.arc x y ∧ ¬(x = u ∧ y = v) ∧ i = old x ∧ j = old y) ∨
    (i = old u ∧ j = a G.n) ∨ (i = a G.n ∧ j = b G.n) ∨ (i = b G.n ∧ j = old v)

variable {n : ℕ}
@[simp] private lemma old_eq {x y : Fin n} : old x = old y ↔ x = y := by
  simp [old]
@[simp] private lemma old_ne_a (x : Fin n) : old x ≠ a n := fun h => Fin.succ_ne_zero x (Fin.succ_inj.mp h)
@[simp] private lemma old_ne_b (x : Fin n) : old x ≠ b n := by simp [old,b]
@[simp] private lemma a_ne_old (x : Fin n) : a n ≠ old x := (old_ne_a x).symm
@[simp] private lemma b_ne_old (x : Fin n) : b n ≠ old x := (old_ne_b x).symm
@[simp] private lemma a_ne_b (n : ℕ) : a n ≠ b n := by simp [a,b]
@[simp] private lemma b_ne_a (n : ℕ) : b n ≠ a n := (a_ne_b n).symm

variable (G : Input) (u v : Fin G.n)

private lemma arc_old (x : Fin G.n) (j : Fin (G.n+2)) :
    (splitArc G u v).arc (old x) j ↔
      (∃ y, G.arc x y ∧ ¬(x = u ∧ y = v) ∧ j = old y) ∨ (x = u ∧ j = a G.n) := by
  simp only [old_eq, old_ne_a, old_ne_b, false_and, or_false]
  constructor
  · rintro (⟨z,y,h,l,rfl,rfl⟩|h)
    · exact .inl ⟨y,h,l,rfl⟩
    · exact .inr h
  · rintro (⟨y,h,l,rfl⟩|h)
    · exact .inl ⟨x,y,h,l,rfl,rfl⟩
    · exact .inr h

private lemma arc_a (j : Fin (G.n+2)) :
    (splitArc G u v).arc (a G.n) j ↔ j = b G.n := by simp

private lemma arc_b (j : Fin (G.n+2)) :
    (splitArc G u v).arc (b G.n) j ↔ j = old v := by simp

private lemma val_branch (M : Finset (Edge n)) (f : Edge n → Tree n) :
    Tree.value (Tree.branch M f) = mex (M.image fun e => Tree.value (f e)) := by
  unfold Tree.branch
  split
  next he =>
    subst M
    rw [Finset.image_empty]
    exact (mex_eq (Finset.notMem_empty 0) (by simp)).symm
  next =>
    change mex (M.attach.image fun e => Tree.value (f e.val)) = _
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_attach, true_and]
    exact ⟨fun ⟨e, h⟩ => ⟨e.val, e.property, h⟩, fun ⟨e, he, h⟩ => ⟨⟨e, he⟩, h⟩⟩

private noncomputable def val (r : ℕ) (x : Fin G.n) (S : Finset (Fin G.n)) :=
  (treeAfter G r x S).value

private noncomputable def opts (r : ℕ) (x : Fin G.n) (S : Finset (Fin G.n)) :=
  (moves G x S).image fun e => val G r e.2 (insert e.2 S)

private lemma val_succ (r : ℕ) (x : Fin G.n) (S : Finset (Fin G.n)) :
    val G (r+1) x S = mex (opts G r x S) := by
  unfold val
  rw [treeAfter, val_branch]
  rfl

private lemma mem_opts (r : ℕ) (x : Fin G.n) (S : Finset (Fin G.n)) (k : ℕ) :
    k ∈ opts G r x S ↔ ∃ y, G.arc x y ∧ y ∉ S ∧ val G r y (insert y S) = k := by
  simp only [opts, Finset.mem_image, moves, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨_, y⟩, ⟨rfl, h, hy⟩, e⟩
    exact ⟨y,h,hy,e⟩
  · rintro ⟨y,h,hy,e⟩
    exact ⟨(x,y),⟨rfl,h,hy⟩,e⟩

private lemma win_iff (r : ℕ) (x : Fin G.n) (S : Finset (Fin G.n)) :
    WinningAfter G r x S ↔ val G r x S ≠ 0 := by
  induction r generalizing x S with
  | zero => simp [WinningAfter, val, treeAfter, Tree.value]
  | succ r ih =>
    rw [WinningAfter, val_succ, mex_ne_zero_iff, opts, Finset.mem_image]
    simp only [ih, ne_eq, not_not]

private lemma val_le_one (r : ℕ) (x : Fin G.n) (S : Finset (Fin G.n))
    (h : ∀ i j, G.arc x i → G.arc x j → i = j) : val G r x S ≤ 1 := by
  cases r with
  | zero => exact Nat.zero_le _
  | succ r =>
    rw [val_succ]
    apply (mex_le_card _).trans
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨p,hp,_,rfl⟩ := (mem_opts _ _ _ _ _).mp hi
    obtain ⟨q,hq,_,rfl⟩ := (mem_opts _ _ _ _ _).mp hj
    rw [h p q hp hq]

private lemma bounds (r : ℕ) (S : Finset (Fin G.n)) (T : Finset (Fin (G.n+2)))
    (d : outdegree G v ≤ 1) (huv : G.arc u v) :
    val G r v S ≤ 1 ∧ val (splitArc G u v) (r+2) (old v) T ≤ 1 := by
  have h : ∀ i j, G.arc v i → G.arc v j → i = j := by
    intro i j hi hj
    exact Finset.card_le_one.mp d i (by simp [hi]) j (by simp [hj])
  refine ⟨val_le_one _ _ _ _ h, val_le_one _ _ _ _ ?_⟩
  intro i j hi hj
  replace hi := (arc_old G u v v i).mp hi
  replace hj := (arc_old G u v v j).mp hj
  rcases hi with ⟨x,hx,lx,rfl⟩|⟨e,rfl⟩ <;> rcases hj with ⟨y,hy,ly,rfl⟩|⟨f,rfl⟩
  · rw [h x y hx hy]
  · exact (lx ⟨f,h x v hx (by subst u; assumption)⟩).elim
  · exact (ly ⟨e,h y v hy (by subst u; assumption)⟩).elim
  · rfl

/-- Once u has been left, there is no further way into the new chain. -/
private lemma spent (r : ℕ) (x : Fin G.n) (S : Finset (Fin G.n))
    (T : Finset (Fin (G.n+2))) (hx : x ≠ u) (hu : u ∈ S)
    (ht : ∀ w, old w ∈ T ↔ w ∈ S) :
    val G r x S = val (splitArc G u v) r (old x) T := by
  induction r generalizing x S T with
  | zero => rfl
  | succ r ih =>
    rw [val_succ, val_succ]
    apply congrArg mex
    ext k
    rw [mem_opts, mem_opts]
    have child (y : Fin G.n) (hy : y ∉ S) :
        val G r y (insert y S) = val (splitArc G u v) r (old y) (insert (old y) T) :=
      ih y _ _ (by rintro rfl; contradiction) (Finset.mem_insert_of_mem hu)
        (by intro w; simp only [Finset.mem_insert, old_eq, ht])
    constructor
    · rintro ⟨y,h,hy,e⟩
      exact ⟨old y, (arc_old G u v x _).mpr (.inl ⟨y,h,fun p => hx p.1,rfl⟩),
        (ht y).not.mpr hy, (child y hy).symm.trans e⟩
    · rintro ⟨j,h,hj,e⟩
      rcases (arc_old G u v x j).mp h with ⟨y,har,_,rfl⟩|⟨eq,_⟩
      · have hy := (ht y).not.mp hj
        exact ⟨y,har,hy,(child y hy).trans e⟩
      · exact (hx eq).elim

private lemma forced (r : ℕ) (x y : Fin G.n) (S : Finset (Fin G.n))
    (h : ∀ z, G.arc x z ↔ z = y) :
    val G (r+1) x S = if y ∈ S then 0 else if val G r y (insert y S) = 0 then 1 else 0 := by
  have low := val_le_one G (r+1) x S
    (fun i j hi hj => ((h i).mp hi).trans ((h j).mp hj).symm)
  have nz : val G (r+1) x S ≠ 0 ↔ y ∉ S ∧ val G r y (insert y S) = 0 := by
    rw [val_succ, mex_ne_zero_iff, mem_opts]
    simp only [h, exists_eq_left]
  split_ifs <;> simp_all
  omega

/-- Entering the chain when the target is already marked gives the opponent
value one. With a fresh target the two forced moves preserve zero and send
every nonzero value to one. -/
private lemma chain (r : ℕ) (S : Finset (Fin G.n)) (hu : u ∈ S) :
    val (splitArc G u v) (r+2) (a G.n) (insert (a G.n) (S.image old)) =
      if v ∈ S then 1 else if val G r v (insert v S) = 0 then 0 else 1 := by
  let T := insert (b G.n) (insert (a G.n) (S.image old))
  have hb : b G.n ∉ insert (a G.n) (S.image old) := by simp
  have ht (w : Fin G.n) : old w ∈ T ↔ w ∈ S := by simp [T]
  rw [forced _ (r+1) _ _ _ (arc_a G u v), if_neg hb,
      forced _ r _ _ _ (arc_b G u v)]
  by_cases hv : v ∈ S
  · rw [if_pos ((ht v).mpr hv), if_pos hv, if_pos rfl]
  · have child := spent G u v r v (insert v S) (insert (old v) T)
      (by rintro rfl; contradiction) (Finset.mem_insert_of_mem hu)
      (by intro w; simp only [Finset.mem_insert, old_eq, ht])
    rw [if_neg ((ht v).not.mpr hv), if_neg hv, ← child]
    split <;> decide

/-- Only membership of zero needs to be preserved after the head has been
visited. Before that visit and with small head outdegree, all option values
are compared. At the first arrival the two bounds of one suffice. -/
private lemma compare (huv : G.arc u v) (r : ℕ) (x : Fin G.n) (S : Finset (Fin G.n))
    (hx : x ∈ S) (hr : G.n < S.card + r) :
    (val G r x S = 0 ↔ val (splitArc G u v) (r+2) (old x) (S.image old) = 0) ∧
    (outdegree G v ≤ 1 → (v ∉ S ∨ x = v) →
      val G r x S = val (splitArc G u v) (r+2) (old x) (S.image old)) := by
  induction r generalizing x S with
  | zero =>
    have upper := Finset.card_le_univ S
    rw [Fintype.card_fin] at upper
    omega
  | succ r ih =>
    have same (k : ℕ) (allowed : k = 0 ∨ (outdegree G v ≤ 1 ∧ v ∉ S)) :
        k ∈ opts G r x S ↔
          k ∈ opts (splitArc G u v) (r+2) (old x) (S.image old) := by
      have child (w : Fin G.n) (hw : w ∉ S) :
          val G r w (insert w S) = k ↔
            val (splitArc G u v) (r+2) (old w) (insert (old w) (S.image old)) = k := by
        have step := ih w (insert w S) (Finset.mem_insert_self _ _)
          (by rw [Finset.card_insert_of_notMem hw]; omega)
        rw [← Finset.image_insert]
        rcases allowed with rfl | ⟨d,hv⟩
        · exact step.1
        · have elig : v ∉ insert w S ∨ w = v := by
            by_cases he : w = v
            · exact .inr he
            · exact .inl (by simp [hv,Ne.symm he])
          rw [step.2 d elig]
      have fresh_entry (e : x = u) :
          val (splitArc G u v) (r+2) (a G.n) (insert (a G.n) (S.image old)) = k ↔
            v ∉ S ∧ val G r v (insert v S) = k := by
        rw [chain G u v r S (e ▸ hx)]
        rcases allowed with rfl | ⟨d,hv⟩
        · split_ifs <;> simp_all only [not_true_eq_false, false_and, not_false_eq_true,
            true_and, iff_self, and_self]
        · have bound := (bounds G u v r (insert v S) ∅ d huv).1
          rw [if_neg hv, and_iff_right hv]
          split <;> omega
      rw [mem_opts, mem_opts]
      constructor
      · rintro ⟨w,h,hw,ew⟩
        by_cases hwuv : x = u ∧ w = v
        · obtain ⟨e,ewv⟩ := hwuv
          subst w
          exact ⟨a G.n, (arc_old G u v x _).mpr (.inr ⟨e,rfl⟩), by simp,
            (fresh_entry e).mpr ⟨hw,ew⟩⟩
        · exact ⟨old w, (arc_old G u v x _).mpr (.inl ⟨w,h,hwuv,rfl⟩),
            by simp [hw], (child w hw).mp ew⟩
      · rintro ⟨j,h,hj,ej⟩
        rcases (arc_old G u v x j).mp h with ⟨w,har,_,rfl⟩|⟨e,rfl⟩
        · have hw : w ∉ S := by simpa using hj
          exact ⟨w,har,hw,(child w hw).mpr ej⟩
        · exact ⟨v,e.symm ▸ huv,(fresh_entry e).mp ej⟩
    have hz : val G (r+1) x S = 0 ↔
        val (splitArc G u v) (r+1+2) (old x) (S.image old) = 0 := by
      rw [← not_iff_not, val_succ, val_succ _ (r+2), ← ne_eq, ← ne_eq, mex_ne_zero_iff, mex_ne_zero_iff]
      exact same 0 (.inl rfl)
    refine ⟨hz, fun d hv => ?_⟩
    rcases hv with hv|rfl
    · rw [val_succ, val_succ _ (r+2)]
      exact congrArg mex (Finset.ext fun k => same k (.inr ⟨d,hv⟩))
    · obtain ⟨lo,hi⟩ := bounds G u x (r+1) S (S.image old) d huv
      omega

/-- The winner is preserved by replacing any one arc with a three-arc path. -/
theorem winning_iff (huv : G.arc u v) :
    Winning (splitArc G u v) ↔ Winning G := by
  have hz := (compare G u v huv G.n G.start {G.start}
    (Finset.mem_singleton_self _) (by simp)).1
  rw [Finset.image_singleton] at hz
  unfold Winning
  rw [win_iff, win_iff]
  exact hz.symm.not

/-- With at most one exit from the head, the initial Grundy value is preserved. -/
theorem value_eq (huv : G.arc u v) (d : outdegree G v ≤ 1) :
    value (splitArc G u v) = value G := by
  have h := (compare G u v huv G.n G.start {G.start}
    (Finset.mem_singleton_self _) (by simp)).2 d
      (by by_cases e : G.start = v
          · exact .inr e
          · exact .inl (by simp [Ne.symm e]))
  rw [Finset.image_singleton] at h
  exact h.symm

/-! ## Degree and coloring invariants -/

/-- Count an unchanged neighborhood, or one with a specified neighbor replaced
by one fresh vertex. This works for both incoming and outgoing neighborhoods. -/
private lemma reroute (P : Fin n → Prop) (Q : Fin (n+2) → Prop) (cut : Fin n)
    (fresh : Fin (n+2)) (active : Prop) (hne : ∀ i, old i ≠ fresh)
    (live : active → P cut)
    (hq : ∀ j, Q j ↔ (∃ i, P i ∧ ¬(active ∧ i = cut) ∧ j = old i) ∨
      (active ∧ j = fresh)) :
    (Finset.univ.filter Q).card = (Finset.univ.filter P).card := by
  symm
  apply Finset.card_bij (fun i _ => if active ∧ i = cut then fresh else old i)
  · intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, (hq _).mpr ?_⟩
    split
    next h => exact .inr ⟨h.1,rfl⟩
    next h => exact .inl ⟨i,(Finset.mem_filter.mp hi).2,h,rfl⟩
  · intro i _ j _ e
    split_ifs at e with h k
    · exact h.2.trans k.2.symm
    · exact (hne j e.symm).elim
    · exact (hne i e).elim
    · exact old_eq.mp e
  · intro j hj
    rcases (hq j).mp (Finset.mem_filter.mp hj).2 with ⟨i,hi,h,rfl⟩ | ⟨h,rfl⟩
    · exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,if_neg h⟩
    · exact ⟨cut,Finset.mem_filter.mpr ⟨Finset.mem_univ _,live h⟩,if_pos ⟨h,rfl⟩⟩

theorem outdegree_old (huv : G.arc u v) (x : Fin G.n) :
    outdegree (splitArc G u v) (old x) = outdegree G x :=
  reroute (G.arc x) ((splitArc G u v).arc (old x)) v (a G.n) (x = u) old_ne_a
    (fun e => e.symm ▸ huv) (arc_old G u v x)

theorem indegree_old (huv : G.arc u v) (y : Fin G.n) :
    indegree (splitArc G u v) (old y) = indegree G y := by
  refine reroute (fun i => G.arc i y) (fun i => (splitArc G u v).arc i (old y))
    u (b G.n) (y = v) old_ne_b (fun e => e.symm ▸ huv) ?_
  intro j
  simp only [old_eq, old_ne_a, old_ne_b, and_false, false_or]
  constructor
  · rintro (⟨x,z,h,l,rfl,rfl⟩|⟨hj,hy⟩)
    · exact .inl ⟨x,h,fun p => l p.symm,rfl⟩
    · exact .inr ⟨hy,hj⟩
  · rintro (⟨x,h,l,rfl⟩|⟨hy,hj⟩)
    · exact .inl ⟨x,y,h,fun p => l p.symm,rfl,rfl⟩
    · exact .inr ⟨hj,hy⟩

private lemma unique_count {m : ℕ} (P : Fin m → Prop) (z : Fin m)
    (h : ∀ i, P i ↔ i = z) : (Finset.univ.filter P).card = 1 := by
  have eq : Finset.univ.filter P = {z} := by ext i; simp [h]
  rw [eq, Finset.card_singleton]

/-- Both inserted vertices have one incoming and one outgoing arc. -/
theorem new_degrees :
    indegree (splitArc G u v) (a G.n) = 1 ∧ outdegree (splitArc G u v) (a G.n) = 1 ∧
    indegree (splitArc G u v) (b G.n) = 1 ∧ outdegree (splitArc G u v) (b G.n) = 1 := by
  unfold indegree outdegree
  refine ⟨unique_count _ (old u) ?_, unique_count _ (b G.n) (arc_a G u v),
    unique_count _ (a G.n) ?_, unique_count _ (old v) (arc_b G u v)⟩ <;> intro j <;> simp

/-- b has the original tail's color, and a has the original head's color. -/
def extendColors (c : Fin G.n → Bool) : Fin (G.n+2) → Bool :=
  Fin.cases (c u) (Fin.cases (c v) c)

theorem bipartition (huv : G.arc u v) (c : Fin G.n → Bool) (hc : Bipartition G c) :
    Bipartition (splitArc G u v) (extendColors G u v c) := by
  intro i j h
  have huv' := hc u v huv
  rcases h with ⟨x,y,hxy,_,rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hc x y hxy
  · exact huv'
  · exact huv'.symm
  · exact huv'

theorem value_of_two_entrances (huv : G.arc u v) (hin : indegree G v = 2)
    (htotal : indegree G v + outdegree G v ≤ 3) :
    value (splitArc G u v) = value G :=
  value_eq G u v huv (by omega)

/-! ## Iterating the selected subdivisions -/

/-- Source degree bounds, including the absence of arcs into the start. -/
def Degrees (D : Input) : Prop :=
  indegree D D.start = 0 ∧
    ∀ x, indegree D x ≤ 2 ∧ outdegree D x ≤ 2 ∧ indegree D x + outdegree D x ≤ 3

theorem degrees (huv : G.arc u v) (h : Degrees G) : Degrees (splitArc G u v) := by
  refine ⟨(indegree_old G u v huv G.start).trans h.1, ?_⟩
  obtain ⟨ia,oa,ib,ob⟩ := new_degrees G u v
  intro j
  have cases : j = b G.n ∨ j = a G.n ∨ ∃ w : Fin G.n, j = old w := by
    refine Fin.cases (.inl rfl) (fun k => .inr ?_) j
    exact Fin.cases (.inl rfl) (fun w => .inr ⟨w,rfl⟩) k
  rcases cases with rfl | rfl | ⟨w,rfl⟩
  · rw [ib, ob]; decide
  · rw [ia, oa]; decide
  · rw [indegree_old _ _ _ huv, outdegree_old _ _ _ huv]
    exact h.2 w

/-- Apply an ordered list of splits. The unsplit original arcs are relabeled
after each operation. The selection of the list is a separate graph problem. -/
def splitList (D : Input) (es : List (Edge D.n)) : Input :=
  match es with
  | [] => D
  | e :: rest => splitList (splitArc D e.1 e.2) (rest.map (Prod.map old old))
termination_by es.length
decreasing_by simp

/-- Any list of distinct arcs with indegree-two heads suffices for these
conclusions. Cycle coverage, connectedness and planarity are separate. -/
theorem splitList_correct (D : Input) (es : List (Edge D.n))
    (hd : Degrees D) (hc : ∃ c, Bipartition D c) (hn : es.Nodup)
    (he : ∀ e ∈ es, D.arc e.1 e.2 ∧ indegree D e.2 = 2) :
    Degrees (splitList D es) ∧ (∃ c, Bipartition (splitList D es) c) ∧
    (Winning (splitList D es) ↔ Winning D) ∧ value (splitList D es) = value D ∧
    (splitList D es).n = D.n + 2 * es.length := by
  induction D, es using splitList.induct with
  | case1 D =>
    rw [splitList]
    exact ⟨hd,hc,Iff.rfl,rfl,by simp⟩
  | case2 D e rest ih =>
    rw [List.map_subtype (g := Prod.map (@old D.n) (@old D.n)) (fun _ _ => rfl),
        List.unattach_attach] at ih
    obtain ⟨h,hi⟩ := he e (List.mem_cons_self ..)
    obtain ⟨c,hc⟩ := hc
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hn
    have ho : Function.Injective (@old D.n) := fun _ _ h => old_eq.mp h
    have hr : ∀ f ∈ rest.map (Prod.map old old),
        (splitArc D e.1 e.2).arc f.1 f.2 ∧ indegree (splitArc D e.1 e.2) f.2 = 2 := by
      intro f hf
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
      obtain ⟨ha,hi⟩ := he j (List.mem_cons_of_mem _ hj)
      have hne' : ¬(j.1 = e.1 ∧ j.2 = e.2) := by
        intro heq
        exact hne ((Prod.ext heq.1 heq.2 : j = e) ▸ hj)
      exact ⟨.inl ⟨j.1,j.2,ha,hne',rfl,rfl⟩, (indegree_old _ _ _ h _).trans hi⟩
    obtain ⟨d',c',w',v',n'⟩ := ih (degrees _ _ _ h hd)
      ⟨_,bipartition _ _ _ h c hc⟩ (hn.map (ho.prodMap ho)) hr
    rw [splitList]
    refine ⟨d',c',w'.trans (winning_iff _ _ _ h),
      v'.trans (value_of_two_entrances _ _ _ h hi (hd.2 e.2).2.2),?_⟩
    rw [n', List.length_map, List.length_cons]
    change D.n + 2 + _ = _
    omega

end PAK.Subdivision
