import PAK.Regular

/-!
# Moving the row game into a physical copy

A bijection on the surviving vertices induces a bijection on legal moves
preserving conflicts. The Node Kayles isomorphism theorem then gives the
ordinary Arc Kayles value on each copy, including arbitrary damaged copies.
-/

namespace PAK
open Lax366914 Lax783278.ArcKayles Lax783278.Grundy
open Construction Data
open scoped Classical

/-- Relabeling the induced graph on a finite position preserves its game
value, even when the two ambient graphs have different vertex types. -/
theorem value_iso {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (S : Finset V) (T : Finset W)
    (f : V → W) (hf : ∀ x ∈ S, f x ∈ T)
    (hi : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y)
    (hs : ∀ y ∈ T, ∃ x ∈ S, f x = y)
    (ha : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ H.Adj (f x) (f y)) :
    value G S = value H T := by
  let F := fun e : V × V => (f e.1, f e.2)
  have inj (e) (he : e ∈ moves G S) (d) (hd : d ∈ moves G S) (h : F e = F d) : e = d := by
    obtain ⟨e₁, e₂, _⟩ := (mem_moves G).mp he
    obtain ⟨d₁, d₂, _⟩ := (mem_moves G).mp hd
    exact Prod.ext (hi _ e₁ _ d₁ (congrArg Prod.fst h)) (hi _ e₂ _ d₂ (congrArg Prod.snd h))
  rw [value_eq_node, value_eq_node]
  refine Lax366914Proofs.SG.value_iso _ _ _ _ F ?_ inj ?_ ?_
  · intro e he
    obtain ⟨u,v,a⟩ := (mem_moves G).mp he
    exact (mem_moves H).mpr ⟨hf _ u, hf _ v, (ha _ u _ v).mp a⟩
  · rintro ⟨x,y⟩ he
    obtain ⟨hx,hy,a⟩ := (mem_moves H).mp he
    obtain ⟨u,hu,eu⟩ := hs x hx
    obtain ⟨v,hv,ev⟩ := hs y hy
    refine ⟨(u,v), (mem_moves G).mpr ⟨hu,hv,(ha _ hu _ hv).mpr ?_⟩, Prod.ext eu ev⟩
    rw [eu,ev]
    exact a
  · intro e he d hd
    obtain ⟨e₁,e₂,_⟩ := (mem_moves G).mp he
    obtain ⟨d₁,d₂,_⟩ := (mem_moves G).mp hd
    have reflEq : F e = F d ↔ e = d := ⟨inj e he d hd, congrArg F⟩
    have eq {x y} (hx : x ∈ S) (hy : y ∈ S) : f x = f y ↔ x = y :=
      ⟨hi _ hx _ hy, congrArg f⟩
    change e ≠ d ∧ touch e d ↔ F e ≠ F d ∧ touch (F e) (F d)
    rw [ne_eq, ne_eq, reflEq]
    simp only [touch, F, eq e₁ d₁, eq e₁ d₂, eq e₂ d₁, eq e₂ d₂]

namespace Core
variable {n : ℕ}

def piece (S : Finset (Vertex n)) (i : Fin n) (k : Fin 38) : Finset (Vertex n) :=
  S.filter fun v => ∃ w, v = limb i k w

theorem mem_piece {S : Finset (Vertex n)} {i k v} :
    v ∈ piece S i k ↔ v ∈ S ∧ ∃ w, v = limb i k w := by
  exact Finset.mem_filter

theorem adj_index {D : Geography.Input} {c : Fin D.n → Bool} {i j : Fin D.n}
    {k l : Fin 38} {u v : Fin 43}
    (a : (graph D c).Adj (limb i k u) (limb j l v)) : i = j ∧ k = l := by
  rcases a.2 with h | h <;> cases h <;> exact ⟨rfl,rfl⟩

theorem adj_limb {D : Geography.Input} {c : Fin D.n → Bool} {i : Fin D.n}
    {k : Fin 38} {u v : Fin 43} :
    (graph D c).Adj (limb i k u) (limb i k v) ↔
      (Tree.graph (copy (lab c i) k)).Adj u.val v.val := by
  constructor
  · rintro ⟨ne,h | h⟩
    · cases h with
      | tree _ _ _ _ p => exact ⟨fun e => ne (congrArg _ (Fin.ext e)), .inl p⟩
    · cases h with
      | tree _ _ _ _ p => exact ⟨fun e => ne (congrArg _ (Fin.ext e)), .inr p⟩
  · rintro ⟨ne,h⟩
    refine ⟨?_, ?_⟩
    · simp only [limb, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]
      exact fun e => ne (congrArg Fin.val e)
    · rcases h with h | h
      · exact .inl (.tree i k u v h)
      · exact .inr (.tree i k v u h)

private def number : Vertex n → ℕ
  | .inr (.inr (_, _, v)) => v.val
  | _ => 0

/-- The copy has its original row value for every surviving subset.
Neither regularity nor a particular post pattern is required. -/
theorem piece_value (D : Geography.Input) (c : Fin D.n → Bool)
    (S : Finset (Vertex D.n)) (i : Fin D.n) (k : Fin 38) :
    value (graph D c) (piece S i k) = Tree.sg (copy (lab c i) k) (slice S i k) := by
  apply value_iso _ _ _ _ number
  · intro x hx
    obtain ⟨h, v, rfl⟩ := mem_piece.mp hx
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  · intro x hx y hy h
    obtain ⟨_,u,rfl⟩ := mem_piece.mp hx
    obtain ⟨_,v,rfl⟩ := mem_piece.mp hy
    exact congrArg (limb i k) (Fin.ext h)
  · intro y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨limb i k u, mem_piece.mpr ⟨(Finset.mem_filter.mp hu).2,u,rfl⟩, rfl⟩
  · intro x hx y hy
    obtain ⟨_,u,rfl⟩ := mem_piece.mp hx
    obtain ⟨_,v,rfl⟩ := mem_piece.mp hy
    exact adj_limb

end Core
end PAK
