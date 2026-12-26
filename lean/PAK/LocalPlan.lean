import PAK.WordMap

/-! A second preparation for the machine proof. The list can be specified
by comparing two incoming row indices. The paper's sharper count for its
own choice of list is independent of this variant. -/
namespace PAK.LocalPlan
open Lax366914.Geography PAK.Subdivision PAK.Prepare PAK.Construction PAK.Core
open Lax783278.Encoding (Graph graphWord)
open Lax434930.PolynomialTime
open scoped Classical

/-- Select an entering arc if its tail has a larger competitor.
With the source degree bounds this is the smaller of two tails. -/
def Pick (D : Input) (i j : Fin D.n) : Prop :=
  D.arc i j ∧ ∃ k, i < k ∧ D.arc k j

def Scan (D : Input) (es : List (Edge D.n)) : Prop :=
  es.Nodup ∧ ∀ i j, (i,j) ∈ es ↔ Pick D i j

theorem exists_scan (D : Input) : ∃ es, Scan D es := by
  let t := (Finset.univ : Finset (Edge D.n)).filter fun e => Pick D e.1 e.2
  exact ⟨t.toList,t.nodup_toList,fun i j => by simp [t]⟩

theorem eligible {D : Input} {es : List (Edge D.n)} (hd : Degrees D) (scan : Scan D es) :
    External.Eligible D es := by
  refine ⟨scan.1,?_⟩
  rintro ⟨i,j⟩ he
  obtain ⟨a,k,lt,b⟩ := (scan.2 i j).mp he
  refine ⟨a,le_antisymm (hd.2 j).1 ?_⟩
  by_contra! h
  have le : indegree D j ≤ 1 := Nat.le_of_lt_succ h
  exact lt.ne (Finset.card_le_one.mp le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)
    k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩))

theorem thin {D : Input} {es : List (Edge D.n)} (scan : Scan D es) (j : Fin D.n) :
    indegree (External.cut D es) j ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi k hk
  have unpack (E : Input) (x y : Fin E.n) (m : x ∈ Finset.univ.filter fun z => E.arc z y) : E.arc x y := (Finset.mem_filter.mp m).2
  have a := unpack (External.cut D es) i j hi
  have b := unpack (External.cut D es) k j hk
  exact le_antisymm
    (le_of_not_gt fun h => b.2 ((scan.2 k j).mpr ⟨b.1,i,h,a.1⟩))
    (le_of_not_gt fun h => a.2 ((scan.2 i j).mpr ⟨a.1,k,h,b.1⟩))

theorem scan_ranked {D : Input} {es : List (Edge D.n)} (scan : Scan D es) :
    External.Ranked (External.graph (splitList D es)) :=
  External.splitList_ranked D es
    (Sink.ranked_of_exception _ D.start (fun j _ => thin scan j))

/-- The local specification has no game, drawing or rank test. -/
def Plan (D G : Input) : Prop :=
  ((∃ i, indegree D i = 2) ∧ ∃ es, Scan D es ∧ G = splitList D es) ∨
  ((∀ i, indegree D i ≤ 1) ∧ ∃ v, outdegree D v = 0 ∧ G = Sink.extend D v)

theorem available (D : Input) (hd : Degrees D) : ∃ G, Plan D G := by
  by_cases h : ∃ i, indegree D i = 2
  · obtain ⟨es,s⟩ := exists_scan D
    exact ⟨_,.inl ⟨h,es,s,rfl⟩⟩
  · have hi (i : Fin D.n) : indegree D i ≤ 1 := by
      have hne : indegree D i ≠ 2 := fun e => h ⟨i,e⟩
      have t := (hd.2 i).1
      omega
    obtain ⟨v,hv⟩ := Sink.exists_sink D hd.1 hi
    exact ⟨_,.inr ⟨hi,v,hv,rfl⟩⟩

theorem ready {D G : Input} (h : Valid D) (plan : Plan D G) : Ready D G := by
  have hd := Reduction.degrees_of_valid h
  rcases plan with ⟨ht,es,s,rfl⟩|⟨hi,v,hv,rfl⟩
  · exact (by_splits D hd h.1.2.1 h.1.1 h.2.1 es (eligible hd s) (scan_ranked s) ht).1
  · exact by_extension D hd h.1.2.1 h.1.1 h.2.1 v hv hi

/-- A printer may choose any suitable labeling and any numbering, even
when the label reversal would give a smaller output. -/
def Prints (D : Input) (w : Word) : Prop :=
  ∃ G, Plan D G ∧ ∃ c, Bipartition G c ∧
    ∃ (m : ℕ) (e : Fin m ≃ ↥(live G c)), graphWord (Target.number (boardGraph G c) e) = w

theorem prints_correct {D : Input} (h : Valid D) {w : Word} (p : Prints D w) :
    ∃ H : Graph, graphWord H = w ∧ Reduction.Correct D H := by
  obtain ⟨G,plan,c,hc,m,e,eq⟩ := p
  exact ⟨_,eq,Reduction.numbered (ready h plan) hc e⟩

theorem prints_exists (D : Input) (h : Valid D) : ∃ w, Prints D w := by
  obtain ⟨G,plan⟩ := available D (Reduction.degrees_of_valid h)
  obtain ⟨c,hc⟩ := (ready h plan).bip
  exact ⟨_,G,plan,c,hc,_,(Fintype.equivFin ↥(live G c)).symm,rfl⟩

end PAK.LocalPlan
