import PAK.Subdivide
/-!
Address5.lean - Claude (Claude Fable 5.2), 25 December 2026.  A suggestion for the printer of Checkpoint 5.

`PAK.Subdivision.splitList D es` numbers its vertices by a recursion:  every split puts two fresh vertices at
0 and 1 and moves all earlier vertices up by two.  A printer that had to produce these numbers would have to
know the position of every selected arc in the list.  It does not have to.  This file shows where every vertex
and every arc of `splitList D es` comes from, with the two fresh vertices of a split named BY THE ARC that was
split and not by a position:

    Address D es G     maps  oldAt : Fin D.n → Fin G.n,   aAt bAt : Edge D.n → Fin G.n   such that
                       every vertex of G is  oldAt i,  or  aAt e  or  bAt e  for an arc e of es,
                       the start of G is  oldAt D.start,  and the arcs of G are exactly
                           oldAt i → oldAt j     for an arc i → j of D that is not in es,
                           oldAt e.1 → aAt e,    aAt e → bAt e,    bAt e → oldAt e.2     for e in es.

                       The three maps are injective (aAt and bAt on the arcs of es) and their images
                       are disjoint.

    address            for a list es without repetition there is an Address D es (splitList D es).

    Address.arc_old_old, arc_old_a, arc_a_b, arc_b_old and five lemmas `no_...`
                       the nine entries of the arc table, in the form that a proof of an edge test can cite:
                           G.arc (oldAt i) (oldAt j) ↔ D.arc i j ∧ (i, j) ∉ es
                           G.arc (oldAt i) (aAt e)   ↔ i = e.1          G.arc (aAt e) (bAt f) ↔ e = f
                           G.arc (bAt e) (oldAt j)   ↔ j = e.2          and no arc of the other five kinds.

Compile it in a built copy of the project:   lake env lean -DautoImplicit=false -DwarningAsError=true Address5.lean
It uses nothing but PAK/Subdivide.lean.
-/
namespace PAK.Address5
open Lax366914.Geography PAK.Subdivision

/-- Where the vertices and arcs of a graph `G` obtained from `D` by splitting the arcs of `es` come from. -/
structure Address (D : Input) (es : List (Edge D.n)) (G : Input) where
  oldAt : Fin D.n → Fin G.n
  aAt : Edge D.n → Fin G.n
  bAt : Edge D.n → Fin G.n
  start : G.start = oldAt D.start
  cover : ∀ x : Fin G.n, (∃ i, x = oldAt i) ∨ (∃ e ∈ es, x = aAt e) ∨ (∃ e ∈ es, x = bAt e)
  arc : ∀ x y : Fin G.n, G.arc x y ↔
    (∃ i j, D.arc i j ∧ (i, j) ∉ es ∧ x = oldAt i ∧ y = oldAt j) ∨
    (∃ e ∈ es, x = oldAt e.1 ∧ y = aAt e) ∨
    (∃ e ∈ es, x = aAt e ∧ y = bAt e) ∨
    (∃ e ∈ es, x = bAt e ∧ y = oldAt e.2)
  inj_old : Function.Injective oldAt
  inj_a : ∀ e ∈ es, ∀ f ∈ es, aAt e = aAt f → e = f
  inj_b : ∀ e ∈ es, ∀ f ∈ es, bAt e = bAt f → e = f
  old_a : ∀ i, ∀ e ∈ es, oldAt i ≠ aAt e
  old_b : ∀ i, ∀ e ∈ es, oldAt i ≠ bAt e
  a_b : ∀ e ∈ es, ∀ f ∈ es, aAt e ≠ bAt f

private theorem old_inj {n : ℕ} {x y : Fin n} : old x = old y ↔ x = y := by simp [old]
private theorem old_ne_a {n : ℕ} (x : Fin n) : old x ≠ a n :=
  fun h => Fin.succ_ne_zero x (Fin.succ_inj.mp h)
private theorem old_ne_b {n : ℕ} (x : Fin n) : old x ≠ b n := by simp [old, b]
private theorem a_ne_b (n : ℕ) : a n ≠ b n := by simp [a, b]

private theorem three {n : ℕ} (j : Fin (n+2)) : j = b n ∨ j = a n ∨ ∃ i, j = old i := by
  refine Fin.cases (.inl rfl) (fun k => .inr ?_) j
  exact Fin.cases (.inl rfl) (fun i => .inr ⟨i, rfl⟩) k

private theorem mem_shift {n : ℕ} {rest : List (Edge n)} {p q : Fin (n+2)}
    (h : (p, q) ∈ rest.map (Prod.map old old)) : ∃ f ∈ rest, old f.1 = p ∧ old f.2 = q := by
  obtain ⟨⟨s, t⟩, hf, e⟩ := List.mem_map.mp h
  simp only [Prod.map_apply, Prod.mk.injEq] at e
  exact ⟨(s, t), hf, e.1, e.2⟩

private theorem shift_injective (n : ℕ) : Function.Injective (Prod.map (@old n) (@old n)) := by
  rintro ⟨p, q⟩ ⟨r, s⟩ h
  simp only [Prod.map_apply, Prod.mk.injEq] at h
  exact Prod.ext (old_inj.mp h.1) (old_inj.mp h.2)

/-- No arc is split:  the graph itself. -/
def Address.nil (D : Input) : Address D [] D where
  oldAt := id
  aAt := fun _ => D.start
  bAt := fun _ => D.start
  start := rfl
  cover := fun x => .inl ⟨x, rfl⟩
  arc := by
    intro x y
    constructor
    · intro h
      exact .inl ⟨x, y, h, by simp, rfl, rfl⟩
    · rintro (⟨i, j, h, -, rfl, rfl⟩ | ⟨e, he, -⟩ | ⟨e, he, -⟩ | ⟨e, he, -⟩)
      · exact h
      · cases he
      · cases he
      · cases he
  inj_old := fun _ _ h => h
  inj_a := by intro e he; cases he
  inj_b := by intro e he; cases he
  old_a := by intro i e he; cases he
  old_b := by intro i e he; cases he
  a_b := by intro e he; cases he

/-- One step of the recursion of `splitList`:  split `e` first, then the shifted rest. -/
def Address.cons {D : Input} (e : Edge D.n) (rest : List (Edge D.n)) {G : Input} (he : e ∉ rest)
    (A : Address (splitArc D e.1 e.2) (rest.map (Prod.map old old)) G) :
    Address D (e :: rest) G where
  oldAt := fun i => A.oldAt (old i)
  aAt := fun f => if f = e then A.oldAt (a D.n) else A.aAt (Prod.map old old f)
  bAt := fun f => if f = e then A.oldAt (b D.n) else A.bAt (Prod.map old old f)
  start := A.start
  cover := by
    intro x
    have ne (f : Edge D.n) (hf : f ∈ rest) : f ≠ e := fun h => he (h ▸ hf)
    rcases A.cover x with ⟨y, rfl⟩ | ⟨f', hf', rfl⟩ | ⟨f', hf', rfl⟩
    · rcases three y with rfl | rfl | ⟨i, rfl⟩
      · exact .inr (.inr ⟨e, List.mem_cons_self .., by simp⟩)
      · exact .inr (.inl ⟨e, List.mem_cons_self .., by simp⟩)
      · exact .inl ⟨i, rfl⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
      exact .inr (.inl ⟨f, List.mem_cons_of_mem _ hf, by simp [ne f hf]⟩)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
      exact .inr (.inr ⟨f, List.mem_cons_of_mem _ hf, by simp [ne f hf]⟩)
  arc := by
    intro x y
    have ne (f : Edge D.n) (hf : f ∈ rest) : f ≠ e := fun h => he (h ▸ hf)
    rw [A.arc x y]
    constructor
    · rintro (⟨i', j', h, hn, rfl, rfl⟩ | ⟨f', hf', rfl, rfl⟩ | ⟨f', hf', rfl, rfl⟩ | ⟨f', hf', rfl, rfl⟩)
      · rcases h with ⟨s, t, hst, hne, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine .inl ⟨s, t, hst, ?_, rfl, rfl⟩
          intro hm
          rcases List.mem_cons.mp hm with h1 | h1
          · exact hne ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
          · exact hn (List.mem_map.mpr ⟨(s, t), h1, rfl⟩)
        · exact .inr (.inl ⟨e, List.mem_cons_self .., rfl, by simp⟩)
        · exact .inr (.inr (.inl ⟨e, List.mem_cons_self .., by simp, by simp⟩))
        · exact .inr (.inr (.inr ⟨e, List.mem_cons_self .., by simp, rfl⟩))
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
        exact .inr (.inl ⟨f, List.mem_cons_of_mem _ hf, rfl, by simp [ne f hf]⟩)
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
        exact .inr (.inr (.inl ⟨f, List.mem_cons_of_mem _ hf, by simp [ne f hf], by simp [ne f hf]⟩))
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
        exact .inr (.inr (.inr ⟨f, List.mem_cons_of_mem _ hf, by simp [ne f hf], rfl⟩))
    · rintro (⟨i, j, h, hn, rfl, rfl⟩ | ⟨f, hf, rfl, rfl⟩ | ⟨f, hf, rfl, rfl⟩ | ⟨f, hf, rfl, rfl⟩)
      · refine .inl ⟨old i, old j, .inl ⟨i, j, h, ?_, rfl, rfl⟩, ?_, rfl, rfl⟩
        · rintro ⟨h1, h2⟩
          exact hn (List.mem_cons.mpr (.inl (Prod.ext h1 h2)))
        · intro hm
          obtain ⟨g, hg, h1, h2⟩ := mem_shift hm
          have eq : g = (i, j) := Prod.ext (old_inj.mp h1) (old_inj.mp h2)
          exact hn (List.mem_cons_of_mem _ (eq ▸ hg))
      · rcases List.mem_cons.mp hf with eq | hf
        · subst eq
          refine .inl ⟨old f.1, a D.n, .inr (.inl ⟨rfl, rfl⟩), ?_, rfl, by simp⟩
          intro hm
          obtain ⟨g, -, -, h2⟩ := mem_shift hm
          exact old_ne_a _ h2
        · exact .inr (.inl ⟨Prod.map old old f, List.mem_map.mpr ⟨f, hf, rfl⟩, rfl, by simp [ne f hf]⟩)
      · rcases List.mem_cons.mp hf with eq | hf
        · subst eq
          refine .inl ⟨a D.n, b D.n, .inr (.inr (.inl ⟨rfl, rfl⟩)), ?_, by simp, by simp⟩
          intro hm
          obtain ⟨g, -, h1, -⟩ := mem_shift hm
          exact old_ne_a _ h1
        · exact .inr (.inr (.inl ⟨Prod.map old old f, List.mem_map.mpr ⟨f, hf, rfl⟩,
            by simp [ne f hf], by simp [ne f hf]⟩))
      · rcases List.mem_cons.mp hf with eq | hf
        · subst eq
          refine .inl ⟨b D.n, old f.2, .inr (.inr (.inr ⟨rfl, rfl⟩)), ?_, by simp, rfl⟩
          intro hm
          obtain ⟨g, -, h1, -⟩ := mem_shift hm
          exact old_ne_b _ h1
        · exact .inr (.inr (.inr ⟨Prod.map old old f, List.mem_map.mpr ⟨f, hf, rfl⟩,
            by simp [ne f hf], rfl⟩))
  inj_old := fun _ _ h => old_inj.mp (A.inj_old h)
  inj_a := by
    intro f hf g hg h
    by_cases hfe : f = e <;> by_cases hge : g = e
    · exact hfe.trans hge.symm
    · have hg' : g ∈ rest := (List.mem_cons.mp hg).resolve_left hge
      have h' : A.oldAt (a D.n) = A.aAt (Prod.map old old g) := by simpa [hfe, hge] using h
      exact absurd h' (A.old_a _ _ (List.mem_map.mpr ⟨g, hg', rfl⟩))
    · have hf' : f ∈ rest := (List.mem_cons.mp hf).resolve_left hfe
      have h' : A.aAt (Prod.map old old f) = A.oldAt (a D.n) := by simpa [hfe, hge] using h
      exact absurd h'.symm (A.old_a _ _ (List.mem_map.mpr ⟨f, hf', rfl⟩))
    · have hf' : f ∈ rest := (List.mem_cons.mp hf).resolve_left hfe
      have hg' : g ∈ rest := (List.mem_cons.mp hg).resolve_left hge
      have h' : A.aAt (Prod.map old old f) = A.aAt (Prod.map old old g) := by simpa [hfe, hge] using h
      exact shift_injective D.n
        (A.inj_a _ (List.mem_map.mpr ⟨f, hf', rfl⟩) _ (List.mem_map.mpr ⟨g, hg', rfl⟩) h')
  inj_b := by
    intro f hf g hg h
    by_cases hfe : f = e <;> by_cases hge : g = e
    · exact hfe.trans hge.symm
    · have hg' : g ∈ rest := (List.mem_cons.mp hg).resolve_left hge
      have h' : A.oldAt (b D.n) = A.bAt (Prod.map old old g) := by simpa [hfe, hge] using h
      exact absurd h' (A.old_b _ _ (List.mem_map.mpr ⟨g, hg', rfl⟩))
    · have hf' : f ∈ rest := (List.mem_cons.mp hf).resolve_left hfe
      have h' : A.bAt (Prod.map old old f) = A.oldAt (b D.n) := by simpa [hfe, hge] using h
      exact absurd h'.symm (A.old_b _ _ (List.mem_map.mpr ⟨f, hf', rfl⟩))
    · have hf' : f ∈ rest := (List.mem_cons.mp hf).resolve_left hfe
      have hg' : g ∈ rest := (List.mem_cons.mp hg).resolve_left hge
      have h' : A.bAt (Prod.map old old f) = A.bAt (Prod.map old old g) := by simpa [hfe, hge] using h
      exact shift_injective D.n
        (A.inj_b _ (List.mem_map.mpr ⟨f, hf', rfl⟩) _ (List.mem_map.mpr ⟨g, hg', rfl⟩) h')
  old_a := by
    intro i f hf h
    by_cases hfe : f = e
    · have h' : A.oldAt (old i) = A.oldAt (a D.n) := by simpa [hfe] using h
      exact old_ne_a i (A.inj_old h')
    · have hf' : f ∈ rest := (List.mem_cons.mp hf).resolve_left hfe
      have h' : A.oldAt (old i) = A.aAt (Prod.map old old f) := by simpa [hfe] using h
      exact A.old_a _ _ (List.mem_map.mpr ⟨f, hf', rfl⟩) h'
  old_b := by
    intro i f hf h
    by_cases hfe : f = e
    · have h' : A.oldAt (old i) = A.oldAt (b D.n) := by simpa [hfe] using h
      exact old_ne_b i (A.inj_old h')
    · have hf' : f ∈ rest := (List.mem_cons.mp hf).resolve_left hfe
      have h' : A.oldAt (old i) = A.bAt (Prod.map old old f) := by simpa [hfe] using h
      exact A.old_b _ _ (List.mem_map.mpr ⟨f, hf', rfl⟩) h'
  a_b := by
    intro f hf g hg h
    by_cases hfe : f = e <;> by_cases hge : g = e
    · have h' : A.oldAt (a D.n) = A.oldAt (b D.n) := by simpa [hfe, hge] using h
      exact a_ne_b D.n (A.inj_old h')
    · have hg' : g ∈ rest := (List.mem_cons.mp hg).resolve_left hge
      have h' : A.oldAt (a D.n) = A.bAt (Prod.map old old g) := by simpa [hfe, hge] using h
      exact A.old_b _ _ (List.mem_map.mpr ⟨g, hg', rfl⟩) h'
    · have hf' : f ∈ rest := (List.mem_cons.mp hf).resolve_left hfe
      have h' : A.aAt (Prod.map old old f) = A.oldAt (b D.n) := by simpa [hfe, hge] using h
      exact A.old_a _ _ (List.mem_map.mpr ⟨f, hf', rfl⟩) h'.symm
    · have hf' : f ∈ rest := (List.mem_cons.mp hf).resolve_left hfe
      have hg' : g ∈ rest := (List.mem_cons.mp hg).resolve_left hge
      have h' : A.aAt (Prod.map old old f) = A.bAt (Prod.map old old g) := by simpa [hfe, hge] using h
      exact A.a_b _ (List.mem_map.mpr ⟨f, hf', rfl⟩) _ (List.mem_map.mpr ⟨g, hg', rfl⟩) h'

private theorem address_of_length (k : ℕ) : ∀ (D : Input) (es : List (Edge D.n)),
    es.length = k → es.Nodup → Nonempty (Address D es (splitList D es)) := by
  induction k with
  | zero =>
    intro D es hk _
    obtain rfl : es = [] := List.eq_nil_of_length_eq_zero hk
    rw [splitList]
    exact ⟨Address.nil D⟩
  | succ k ih =>
    intro D es hk nodup
    cases es with
    | nil => simp at hk
    | cons e rest =>
      rw [splitList]
      have hn := List.nodup_cons.mp nodup
      obtain ⟨A⟩ := ih (splitArc D e.1 e.2) (rest.map (Prod.map old old))
        (by simpa using hk) (hn.2.map (shift_injective D.n))
      exact ⟨Address.cons e rest hn.1 A⟩

/-- Every vertex and every arc of `splitList D es`, addressed by the arcs of `es` themselves. -/
theorem address (D : Input) (es : List (Edge D.n)) (nodup : es.Nodup) :
    Nonempty (Address D es (splitList D es)) :=
  address_of_length es.length D es rfl nodup

section table
variable {D G : Input} {es : List (Edge D.n)} (A : Address D es G)

theorem Address.arc_old_old (i j : Fin D.n) :
    G.arc (A.oldAt i) (A.oldAt j) ↔ D.arc i j ∧ (i, j) ∉ es := by
  rw [A.arc]
  constructor
  · rintro (⟨i', j', h, hn, hx, hy⟩ | ⟨e, he, -, hy⟩ | ⟨e, he, hx, -⟩ | ⟨e, he, hx, -⟩)
    · obtain rfl := A.inj_old hx
      obtain rfl := A.inj_old hy
      exact ⟨h, hn⟩
    · exact absurd hy (A.old_a _ _ he)
    · exact absurd hx (A.old_a _ _ he)
    · exact absurd hx (A.old_b _ _ he)
  · rintro ⟨h, hn⟩
    exact .inl ⟨i, j, h, hn, rfl, rfl⟩

theorem Address.arc_old_a (i : Fin D.n) {e : Edge D.n} (he : e ∈ es) :
    G.arc (A.oldAt i) (A.aAt e) ↔ i = e.1 := by
  rw [A.arc]
  constructor
  · rintro (⟨i', j', -, -, -, hy⟩ | ⟨f, hf, hx, hy⟩ | ⟨f, hf, hx, -⟩ | ⟨f, hf, hx, -⟩)
    · exact absurd hy.symm (A.old_a _ _ he)
    · obtain rfl := A.inj_a _ he _ hf hy
      exact A.inj_old hx
    · exact absurd hx (A.old_a _ _ hf)
    · exact absurd hx (A.old_b _ _ hf)
  · rintro rfl
    exact .inr (.inl ⟨e, he, rfl, rfl⟩)

theorem Address.arc_a_b {e f : Edge D.n} (he : e ∈ es) (hf : f ∈ es) :
    G.arc (A.aAt e) (A.bAt f) ↔ e = f := by
  rw [A.arc]
  constructor
  · rintro (⟨i', j', -, -, hx, -⟩ | ⟨g, hg, hx, -⟩ | ⟨g, hg, hx, hy⟩ | ⟨g, hg, hx, -⟩)
    · exact absurd hx.symm (A.old_a _ _ he)
    · exact absurd hx.symm (A.old_a _ _ he)
    · exact (A.inj_a _ he _ hg hx).trans (A.inj_b _ hf _ hg hy).symm
    · exact absurd hx (A.a_b _ he _ hg)
  · rintro rfl
    exact .inr (.inr (.inl ⟨e, he, rfl, rfl⟩))

theorem Address.arc_b_old {e : Edge D.n} (he : e ∈ es) (j : Fin D.n) :
    G.arc (A.bAt e) (A.oldAt j) ↔ j = e.2 := by
  rw [A.arc]
  constructor
  · rintro (⟨i', j', -, -, hx, -⟩ | ⟨f, hf, hx, -⟩ | ⟨f, hf, hx, -⟩ | ⟨f, hf, hx, hy⟩)
    · exact absurd hx.symm (A.old_b _ _ he)
    · exact absurd hx.symm (A.old_b _ _ he)
    · exact absurd hx.symm (A.a_b _ hf _ he)
    · obtain rfl := A.inj_b _ he _ hf hx
      exact A.inj_old hy
  · rintro rfl
    exact .inr (.inr (.inr ⟨e, he, rfl, rfl⟩))

theorem Address.no_old_b (i : Fin D.n) {e : Edge D.n} (he : e ∈ es) : ¬ G.arc (A.oldAt i) (A.bAt e) := by
  rw [A.arc]
  rintro (⟨i', j', -, -, -, hy⟩ | ⟨f, hf, -, hy⟩ | ⟨f, hf, hx, -⟩ | ⟨f, hf, hx, -⟩)
  · exact A.old_b _ _ he hy.symm
  · exact A.a_b _ hf _ he hy.symm
  · exact A.old_a _ _ hf hx
  · exact A.old_b _ _ hf hx

theorem Address.no_a_old {e : Edge D.n} (he : e ∈ es) (j : Fin D.n) : ¬ G.arc (A.aAt e) (A.oldAt j) := by
  rw [A.arc]
  rintro (⟨i', j', -, -, hx, -⟩ | ⟨f, hf, hx, -⟩ | ⟨f, hf, -, hy⟩ | ⟨f, hf, hx, -⟩)
  · exact A.old_a _ _ he hx.symm
  · exact A.old_a _ _ he hx.symm
  · exact A.old_b _ _ hf hy
  · exact A.a_b _ he _ hf hx

theorem Address.no_a_a {e f : Edge D.n} (he : e ∈ es) (hf : f ∈ es) : ¬ G.arc (A.aAt e) (A.aAt f) := by
  rw [A.arc]
  rintro (⟨i', j', -, -, hx, -⟩ | ⟨g, hg, hx, -⟩ | ⟨g, hg, -, hy⟩ | ⟨g, hg, hx, -⟩)
  · exact A.old_a _ _ he hx.symm
  · exact A.old_a _ _ he hx.symm
  · exact A.a_b _ hf _ hg hy
  · exact A.a_b _ he _ hg hx

theorem Address.no_b_a {e f : Edge D.n} (he : e ∈ es) (hf : f ∈ es) : ¬ G.arc (A.bAt e) (A.aAt f) := by
  rw [A.arc]
  rintro (⟨i', j', -, -, hx, -⟩ | ⟨g, hg, hx, -⟩ | ⟨g, hg, hx, -⟩ | ⟨g, hg, -, hy⟩)
  · exact A.old_b _ _ he hx.symm
  · exact A.old_b _ _ he hx.symm
  · exact A.a_b _ hg _ he hx.symm
  · exact A.old_a _ _ hf hy.symm

theorem Address.no_b_b {e f : Edge D.n} (he : e ∈ es) (hf : f ∈ es) : ¬ G.arc (A.bAt e) (A.bAt f) := by
  rw [A.arc]
  rintro (⟨i', j', -, -, hx, -⟩ | ⟨g, hg, hx, -⟩ | ⟨g, hg, hx, -⟩ | ⟨g, hg, -, hy⟩)
  · exact A.old_b _ _ he hx.symm
  · exact A.old_b _ _ he hx.symm
  · exact A.a_b _ hg _ he hx.symm
  · exact A.old_b _ _ hf hy.symm

end table


end PAK.Address5
