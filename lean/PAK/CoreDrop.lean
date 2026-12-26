import PAK.CorePosts

/-! Removing an edge of the core removes both endpoints and the other
neighbor of each. The two kinds of posts keep all four vertices distinct. -/
namespace PAK.External
open Lax366914.Geography PAK.Subdivision
open scoped Classical
variable {D : Input} {es : List (Edge D.n)} {u v : Fin D.n}

private theorem two_in (h : Sum.inl v ∈ active D es) :
    ∃ i j, i ≠ j ∧ D.arc i v ∧ D.arc j v ∧ Sum.inr i ∈ active D es ∧ Sum.inr j ∈ active D es := by
  obtain ⟨i,a,j,b,ne,f,g⟩ := thick_core _ _ h
  rcases i with i|i
  · exact False.elim f
  rcases j with j|j
  · exact False.elim g
  exact ⟨i,j,fun e => ne (congrArg Sum.inr e),f.1,g.1,a,b⟩

private theorem two_out (h : Sum.inr u ∈ active D es) :
    ∃ i j, i ≠ j ∧ D.arc u i ∧ D.arc u j ∧ Sum.inl i ∈ active D es ∧ Sum.inl j ∈ active D es := by
  obtain ⟨i,a,j,b,ne,f,g⟩ := thick_core _ _ h
  rcases i with i|i
  · rcases j with j|j
    · exact ⟨i,j,fun e => ne (congrArg Sum.inl e),f.1,g.1,a,b⟩
    · exact False.elim g
  · exact False.elim f

private theorem monotone (e : Edge D.n) : active D (e::es) ⊆ active D es := by
  apply core_subset
  rintro (i|i) (j|j) a
  · exact False.elim a
  · exact ⟨a.1,fun h => a.2 (List.mem_cons_of_mem _ h)⟩
  · exact ⟨a.1,fun h => a.2 (List.mem_cons_of_mem _ h)⟩
  · exact False.elim a

theorem drop_four (hd : Degrees D) (arc : D.arc u v)
    (hu : Sum.inr u ∈ active D es) (hv : Sum.inl v ∈ active D es) :
    (active D ((u,v)::es)).card + 4 ≤ (active D es).card := by
  let r := (u,v)::es
  obtain ⟨i,j,nij,ai,aj,mi,mj⟩ := two_in hv
  obtain ⟨k,l,nkl,ak,al,mk,ml⟩ := two_out hu
  have noA (a : Sum.inl v ∈ active D r) : False :=
    ((entrance hd a).2 u arc).2 (List.mem_cons_self ..)
  have noB (a : Sum.inr u ∈ active D r) : False :=
    ((exitPost hd a).2 v arc).2 (List.mem_cons_self ..)
  have out (x) (h : D.arc x v) : Sum.inr x ∉ active D r :=
    fun hx => noA (((exitPost hd hx).2 v h).1)
  have inn (x) (h : D.arc u x) : Sum.inl x ∉ active D r :=
    fun hx => noB (((entrance hd hx).2 u h).1)
  let s : Finset (Post D.n) := {Sum.inr i,Sum.inr j,Sum.inl k,Sum.inl l}
  have four : s.card = 4 := by simp [s,nij,nkl]
  have sub : s ⊆ active D es \ active D r := by
    simp only [s, Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_sdiff]
    exact ⟨⟨mi,out i ai⟩,⟨mj,out j aj⟩,⟨mk,inn k ak⟩,ml,inn l al⟩
  have size := Finset.card_le_card sub
  rw [four, Finset.card_sdiff_of_subset (monotone _)] at size
  change (active D ((u,v)::es)).card + 4 ≤ _
  omega

theorem choose_edge (hd : Degrees D) (non : (active D es).Nonempty) :
    ∃ e : Edge D.n, e ∉ es ∧ D.arc e.1 e.2 ∧ indegree D e.2 = 2 ∧
      (active D (e::es)).card + 4 ≤ (active D es).card := by
  obtain ⟨v,hv⟩ : ∃ v, Sum.inl v ∈ active D es := by
    obtain ⟨v|u,h⟩ := non
    · exact ⟨v,h⟩
    · obtain ⟨v,_,_,_,_,mv,_⟩ := two_out h
      exact ⟨v,mv⟩
  obtain ⟨u,_,_,a,_,mu,_⟩ := two_in hv
  have t := entrance hd hv
  exact ⟨(u,v),(t.2 u a).2,a,t.1,drop_four hd a mu hv⟩

end PAK.External
