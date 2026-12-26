import PAK.Key
import PAK.Address5

/-! In split mode the head of a selected arc is enough to identify it.
Use Claude's address lemma to connect the three tags with the vertices
created by the successive subdivisions, in any order of the scan list. -/
namespace PAK.Keys
open Lax366914.Geography PAK.LocalPlan PAK.Subdivision PAK.Address5
open scoped Classical

namespace Split
variable {D G : Input} {es : List (Edge D.n)}

private theorem smaller (hd : Degrees D) {i j y : Fin D.n}
    (p : Pick D i y) (arc : D.arc j y) : i ≤ j := by
  obtain ⟨a,k,lt,b⟩ := p
  let t := Finset.univ.filter fun x => D.arc x y
  have sub : ({i,k} : Finset _) ⊆ t := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have cap : t.card ≤ 2 := (hd.2 y).1
  have eq := Finset.eq_of_subset_of_card_le sub (cap.trans_eq (Finset.card_pair lt.ne).symm)
  have mem : j ∈ ({i,k} : Finset _) := by
    rw [eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,arc⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact le_rfl
  · exact lt.le

/-- At most one selected tail at each head. -/
theorem unique (hd : Degrees D) {i j y : Fin D.n} (p : Pick D i y)
    (q : Pick D j y) : i = j :=
  le_antisymm (smaller hd p q.1) (smaller hd q p.1)

private noncomputable def chosen (D : Input) (j : Fin D.n) : Edge D.n :=
  (if h : double D j then Classical.choose h else D.start, j)

private noncomputable def lookup (A : Address D es G) (x : Key D.n) : Fin G.n :=
  if x.2 = 0 then A.oldAt x.1 else
    if x.2 = 1 then A.aAt (chosen D x.1) else A.bAt (chosen D x.1)

variable (hd : Degrees D) (hs : splitting D) (scan : Scan D es) (A : Address D es G)

include hs scan in
private theorem kinds (x : Key D.n) (h : present D x) :
    (∃ i, x = (i,0)) ∨ (∃ e ∈ es, x = (e.2,1)) ∨ (∃ e ∈ es, x = (e.2,2)) := by
  obtain ⟨j,t⟩ := x
  rcases h with hz|⟨i,p⟩|⟨contra,_⟩
  · exact .inl ⟨j, Prod.ext rfl hz⟩
  · have hm := (scan.2 i j).mpr p
    have cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases cases with rfl|rfl|rfl
    · exact .inl ⟨j,rfl⟩
    · exact .inr (.inl ⟨_,hm,rfl⟩)
    · exact .inr (.inr ⟨_,hm,rfl⟩)
  · exact (contra hs).elim

include hd scan
private theorem recover {e : Edge D.n} (he : e ∈ es) : chosen D e.2 = e := by
  have p : Pick D e.1 e.2 := (scan.2 e.1 e.2).mp he
  have d : double D e.2 := ⟨_,p⟩
  unfold chosen
  rw [dif_pos d]
  exact Prod.ext (unique hd (Classical.choose_spec d) p) rfl

private theorem one {e : Edge D.n} (he : e ∈ es) : lookup A (e.2,1) = A.aAt e := by
  simp [lookup,recover hd scan he]

private theorem two {e : Edge D.n} (he : e ∈ es) : lookup A (e.2,2) = A.bAt e := by
  simp [lookup,recover hd scan he]

omit hd scan in
private theorem zero (i : Fin D.n) : lookup A (i,0) = A.oldAt i := rfl

private theorem pick_head {e : Edge D.n} (he : e ∈ es) (i : Fin D.n) :
    Pick D i e.2 ↔ i = e.1 := by
  have p := (scan.2 e.1 e.2).mp he
  exact ⟨fun h => unique hd h p,fun h => h.symm ▸ p⟩

private theorem head_eq {e f : Edge D.n} (he : e ∈ es) (hf : f ∈ es) :
    e.2 = f.2 ↔ e = f := by
  refine ⟨fun h => ?_,congrArg Prod.snd⟩
  exact (recover hd scan he).symm.trans ((congrArg (chosen D) h).trans (recover hd scan hf))

private theorem onto (j : Fin G.n) : ∃ x, present D x ∧ lookup A x = j := by
  rcases A.cover j with ⟨i,rfl⟩|⟨e,he,rfl⟩|⟨e,he,rfl⟩
  · exact ⟨(i,0),.inl rfl,zero A i⟩
  · exact ⟨(e.2,1),.inr (.inl ⟨e.1,(scan.2 _ _).mp he⟩),one hd scan A he⟩
  · exact ⟨(e.2,2),.inr (.inl ⟨e.1,(scan.2 _ _).mp he⟩),two hd scan A he⟩

include hs

private theorem inj (x y : Key D.n) (hx : present D x) (hy : present D y)
    (h : lookup A x = lookup A y) : x = y := by
  rcases kinds hs scan x hx with ⟨i,rfl⟩|⟨e,he,rfl⟩|⟨e,he,rfl⟩ <;>
    rcases kinds hs scan y hy with ⟨j,rfl⟩|⟨f,hf,rfl⟩|⟨f,hf,rfl⟩
  · exact Prod.ext (A.inj_old h) rfl
  · rw [zero,one hd scan A hf] at h
    exact (A.old_a _ _ hf h).elim
  · rw [zero,two hd scan A hf] at h
    exact (A.old_b _ _ hf h).elim
  · rw [one hd scan A he,zero] at h
    exact (A.old_a _ _ he h.symm).elim
  · rw [one hd scan A he,one hd scan A hf] at h
    rw [A.inj_a _ he _ hf h]
  · rw [one hd scan A he,two hd scan A hf] at h
    exact (A.a_b _ he _ hf h).elim
  · rw [two hd scan A he,zero] at h
    exact (A.old_b _ _ he h.symm).elim
  · rw [two hd scan A he,one hd scan A hf] at h
    exact (A.a_b _ hf _ he h.symm).elim
  · rw [two hd scan A he,two hd scan A hf] at h
    rw [A.inj_b _ he _ hf h]

private theorem edges (x y : Key D.n) (hx : present D x) (hy : present D y) :
    step D x y ↔ G.arc (lookup A x) (lookup A y) := by
  rcases kinds hs scan x hx with ⟨i,rfl⟩|⟨e,he,rfl⟩|⟨e,he,rfl⟩ <;>
    rcases kinds hs scan y hy with ⟨j,rfl⟩|⟨f,hf,rfl⟩|⟨f,hf,rfl⟩
  · rw [zero,zero,A.arc_old_old,scan.2]
    simp [step]
  · rw [zero,one hd scan A hf,A.arc_old_a _ hf]
    simpa [step,hs] using pick_head hd scan hf i
  · rw [zero,two hd scan A hf]
    simp [step,A.no_old_b _ hf]
  · rw [one hd scan A he,zero]
    simp [step,A.no_a_old he]
  · rw [one hd scan A he,one hd scan A hf]
    simp [step,A.no_a_a he hf]
  · rw [one hd scan A he,two hd scan A hf,A.arc_a_b he hf]
    simpa [step] using head_eq hd scan he hf
  · rw [two hd scan A he,zero,A.arc_b_old he]
    simp [step,hs,eq_comm]
  · rw [two hd scan A he,one hd scan A hf]
    simp [step,hs,A.no_b_a he hf]
  · rw [two hd scan A he,two hd scan A hf]
    simp [step,A.no_b_b he hf]

end Split

/-- The split construction can be printed with keys for the head and
the tag alone, independently of the order of the selected arcs. -/
theorem layout_split (D : Input) (hd : Degrees D) (hs : splitting D) (es : List (Edge D.n))
    (scan : Scan D es) : Nonempty (Layout D (splitList D es)) := by
  obtain ⟨A⟩ := address D es scan.1
  exact ⟨⟨Split.lookup A,A.start.symm,Split.inj hd hs scan A,Split.onto hd scan A,
    Split.edges hd hs scan A⟩⟩

end PAK.Keys
