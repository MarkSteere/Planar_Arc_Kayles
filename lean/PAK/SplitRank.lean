import PAK.CorePosts

/-! Transfer an elimination order on the external posts after cutting
selected arcs to the post graph of the actual sequence of subdivisions. -/
namespace PAK.External
open Lax366914.Geography PAK.Subdivision

variable {n : ℕ}

private def shift : Post n → Post (n+2) := Sum.map old old

private def lifted (r : Post n → ℕ) : Post (n+2) → ℕ
  | .inl i => Fin.cases 2 (Fin.cases 0 (fun u => r (.inl u) + 4)) i
  | .inr i => Fin.cases 3 (Fin.cases 1 (fun u => r (.inr u) + 4)) i

private theorem lifted_shift (r : Post n → ℕ) (x : Post n) :
    lifted r (shift x) = r x + 4 := by cases x <;> rfl

private theorem part (x : Post (n+2)) :
    x = .inl (a n) ∨ x = .inr (a n) ∨ x = .inl (b n) ∨ x = .inr (b n) ∨
    ∃ u : Post n, x = shift u := by
  rcases x with i|i
  · refine Fin.cases (Or.inr (Or.inr (Or.inl rfl))) (fun j => ?_) i
    refine Fin.cases (Or.inl rfl) (fun k => ?_) j
    exact .inr (.inr (.inr (.inr ⟨.inl k,rfl⟩)))
  · refine Fin.cases (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun j => ?_) i
    refine Fin.cases (Or.inr (Or.inl rfl)) (fun k => ?_) j
    exact .inr (.inr (.inr (.inr ⟨.inr k,rfl⟩)))

private theorem lifted_inj {r : Post n → ℕ} (inj : Function.Injective r) :
    Function.Injective (lifted r) := by
  intro x y eq
  rcases part x with rfl|rfl|rfl|rfl|⟨u,rfl⟩ <;>
    rcases part y with rfl|rfl|rfl|rfl|⟨v,rfl⟩ <;>
    first | rfl | (simp only [lifted_shift,
      show lifted r (.inl (a n)) = 0 from rfl, show lifted r (.inr (a n)) = 1 from rfl,
      show lifted r (.inl (b n)) = 2 from rfl, show lifted r (.inr (b n)) = 3 from rfl] at eq; try omega)
  exact congrArg shift (inj (Nat.add_right_cancel eq))

private theorem later {r : Post n → ℕ} {x : Post n} {y : Post (n+2)}
    (lt : lifted r (shift x) < lifted r y) :
    ∃ z : Post n, y = shift z ∧ r x < r z := by
  rw [lifted_shift] at lt
  rcases part y with rfl|rfl|rfl|rfl|⟨z,rfl⟩
  · change r x + 4 < 0 at lt
    omega
  · change r x + 4 < 1 at lt
    omega
  · change r x + 4 < 2 at lt
    omega
  · change r x + 4 < 3 at lt
    omega
  · rw [lifted_shift] at lt
    exact ⟨z,rfl,by omega⟩

@[simp] private theorem old_eq {x y : Fin n} : old x = old y ↔ x = y := by
  simp [old]
@[simp] private theorem old_ne_a (x : Fin n) :
    old x ≠ a n := fun h => Fin.succ_ne_zero x (Fin.succ_inj.mp h)
@[simp] private theorem old_ne_b (x : Fin n) : old x ≠ b n := by simp [old,b]
@[simp] private theorem a_ne_old (x : Fin n) : a n ≠ old x := (old_ne_a x).symm
@[simp] private theorem b_ne_old (x : Fin n) : b n ≠ old x := (old_ne_b x).symm
@[simp] private theorem a_ne_b (n : ℕ) : a n ≠ b n := by simp [a,b]
@[simp] private theorem b_ne_a (n : ℕ) : b n ≠ a n := (a_ne_b n).symm

variable (D : Input) (u v : Fin D.n) (rest : List (Edge D.n))
local notation "H" => cut (splitArc D u v) (rest.map (Prod.map old old))
local notation "J" => cut D ((u,v) :: rest)

private theorem from_old {i j : Fin D.n}
    (e : (H).arc (old i) (old j)) : (J).arc i j := by
  obtain ⟨h,hm⟩ := e
  have hne : (i,j) ∉ rest := fun hin =>
    hm (List.mem_map.mpr ⟨(i,j),hin,rfl⟩)
  change D.arc i j ∧ (i,j) ∉ (u,v) :: rest
  simp at h
  simpa [hne] using h

private theorem back {i j : Post D.n}
    (e : (graph (H)).Adj (shift i) (shift j)) :
    (graph (J)).Adj i j := by
  cases i <;> cases j
  · exact e
  · exact from_old D u v rest e
  · exact from_old D u v rest e
  · exact e

private theorem neighbor_Aa (y : Post (D.n+2))
    (e : (graph (H)).Adj (.inl (a D.n)) y) : y = .inr (old u) := by
  cases y with
  | inl => exact False.elim e
  | inr j =>
    have f : (splitArc D u v).arc j (a D.n) := e.1
    simp at f
    exact congrArg Sum.inr f

private theorem neighbor_Ba (y : Post (D.n+2))
    (e : (graph (H)).Adj (.inr (a D.n)) y) : y = .inl (b D.n) := by
  cases y with
  | inr => exact False.elim e
  | inl j =>
    have f : (splitArc D u v).arc (a D.n) j := e.1
    simp at f
    exact congrArg Sum.inl f

private theorem neighbor_Ab (y : Post (D.n+2))
    (e : (graph (H)).Adj (.inl (b D.n)) y) : y = .inr (a D.n) := by
  cases y with
  | inl => exact False.elim e
  | inr j =>
    have f : (splitArc D u v).arc j (b D.n) := e.1
    simp at f
    exact congrArg Sum.inr f

private theorem neighbor_Bb (y : Post (D.n+2))
    (e : (graph (H)).Adj (.inr (b D.n)) y) : y = .inl (old v) := by
  cases y with
  | inr => exact False.elim e
  | inl j =>
    have f : (splitArc D u v).arc (b D.n) j := e.1
    simp at f
    exact congrArg Sum.inl f

/-- Each of the four new posts has at most one neighbor. By placing them
before every old post, no old post gains a later neighbor. -/
private theorem transfer (h : Ranked (graph (J))) : Ranked (graph (H)) := by
  obtain ⟨r,inj,one⟩ := h
  refine ⟨lifted r,lifted_inj inj,?_⟩
  intro x y z ey ez ly lz
  rcases part x with rfl|rfl|rfl|rfl|⟨i,rfl⟩
  · exact (neighbor_Aa _ _ _ _ y ey).trans (neighbor_Aa _ _ _ _ z ez).symm
  · exact (neighbor_Ba _ _ _ _ y ey).trans (neighbor_Ba _ _ _ _ z ez).symm
  · exact (neighbor_Ab _ _ _ _ y ey).trans (neighbor_Ab _ _ _ _ z ez).symm
  · exact (neighbor_Bb _ _ _ _ y ey).trans (neighbor_Bb _ _ _ _ z ez).symm
  · obtain ⟨j,rfl,hj⟩ := later ly
    obtain ⟨k,rfl,hk⟩ := later lz
    exact congrArg shift (one i j k (back _ _ _ _ ey) (back _ _ _ _ ez) hj hk)

/-- The external graph remains ranked when the cut arcs are realized
by actual length-three replacements in the directed input. -/
theorem splitList_ranked (D : Input) (es : List (Edge D.n))
    (hr : Ranked (graph (cut D es))) : Ranked (graph (splitList D es)) := by
  induction D, es using splitList.induct with
  | case1 D =>
    have eq : cut D [] = D := by cases D; simp [cut]
    rw [splitList]
    rwa [eq] at hr
  | case2 D e rest ih =>
    rw [List.map_subtype (g := Prod.map (@old D.n) (@old D.n)) (fun _ _ => rfl),
      List.unattach_attach] at ih
    rw [splitList]
    exact ih (transfer D e.1 e.2 rest hr)

end PAK.External
