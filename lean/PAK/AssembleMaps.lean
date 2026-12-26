import PAK.AssembleBase
import PAK.SiteModel

/-! The two inclusions used to insert the next site in the intermediate graph. -/
namespace PAK.Geometry.Assembly
open Lax366914 PAK.Construction PAK.Data
open scoped Classical

variable {n : ℕ} (c : Fin n → Bool) (s : Finset (Fin n)) (i : Fin n)

/-- Relabel an ordinary site by its location in the ambient board. -/
def locate : SiteV (lab c i) → Vertex n
  | .inl _ => A i
  | .inr (.inl _) => B i
  | .inr (.inr ⟨(k,v),_⟩) => limb i k v

theorem locate_inj : Function.Injective (locate c i) := by
  rintro (a | b | ⟨⟨k,v⟩,h⟩) (a' | b' | ⟨⟨l,w⟩,h'⟩) eq <;>
    simp only [locate,A,B,limb,Sum.inr.injEq,Prod.mk.injEq,
      true_and, reduceCtorEq,Subtype.mk.injEq] at eq ⊢
  exact eq

def oldPart (x : Frame c s) : Frame c (insert i s) := by
  refine ⟨x.val,?_⟩
  rcases x with ⟨a | b | ⟨j,k,v⟩,h⟩
  · trivial
  · trivial
  · exact ⟨Finset.mem_insert_of_mem h.1,h.2⟩

def newPart (x : SiteV (lab c i)) : Frame c (insert i s) := by
  refine ⟨locate c i x,?_⟩
  rcases x with a | b | ⟨⟨k,v⟩,h⟩
  · trivial
  · trivial
  · exact ⟨Finset.mem_insert_self _ _, h⟩

theorem old_inj : Function.Injective (oldPart c s i) :=
  fun _ _ eq => Subtype.ext (congrArg (fun x : Frame c (insert i s) => x.val) eq)

theorem new_inj : Function.Injective (newPart c s i) :=
  fun _ _ eq => locate_inj c i (congrArg (fun x : Frame c (insert i s) => x.val) eq)

theorem overlap (hi : i ∉ s) (u : Frame c s) (v : SiteV (lab c i))
    (eq : oldPart c s i u = newPart c s i v) :
    v = sa (lab c i) ∨ v = sb (lab c i) := by
  rcases v with ⟨⟩ | ⟨⟩ | ⟨⟨k,v⟩,hv⟩
  · exact .inl rfl
  · exact .inr rfl
  · have p : u.val = limb i k v := congrArg (fun x : Frame c (insert i s) => x.val) eq
    have q := u.property
    rw [p] at q
    exact (hi q.1).elim

theorem cover (x : Frame c (insert i s)) :
    (∃ u, oldPart c s i u = x) ∨ (∃ v, newPart c s i v = x) := by
  rcases x with ⟨a | b | ⟨j,k,v⟩,h⟩
  · exact .inl ⟨fa c s a,rfl⟩
  · exact .inl ⟨fb c s b,rfl⟩
  · rcases Finset.mem_insert.mp h.1 with rfl | hj
    · exact .inr ⟨sv _ k v h.2,rfl⟩
    · exact .inl ⟨⟨limb j k v,hj,h.2⟩,rfl⟩

variable {D : Geography.Input} {c : Fin D.n → Bool} {s : Finset (Fin D.n)}
  {i : Fin D.n}

private def inherited (D : Geography.Input) (c : Fin D.n → Bool)
    (s : Finset (Fin D.n)) (i : Fin D.n) (x y : Frame c (insert i s)) :=
  (∃ u v, (frame D c s).Adj u v ∧ oldPart c s i u = x ∧ oldPart c s i v = y) ∨
  (∃ u v, (siteGraph (lab c i)).Adj u v ∧ newPart c s i u = x ∧ newPart c s i v = y)

private theorem old_edge {x y : Frame c (insert i s)} (ne : x ≠ y)
    (h : Wire D c x.val y.val ∨ ∃ j, x.val = B j ∧ y.val = A j)
    (hx : included c s x.val) (hy : included c s y.val) : inherited D c s i x y := by
  have diff : (⟨x.val,hx⟩ : Frame c s) ≠ ⟨y.val,hy⟩ :=
    fun e => ne (Subtype.ext (congrArg (fun z : Frame c s => z.val) e))
  exact .inl ⟨_,_,⟨diff, .inl h⟩,rfl,rfl⟩

private theorem new_edge {x y : Frame c (insert i s)} (ne : x ≠ y)
    (u v : SiteV (lab c i)) (e : SiteWire (lab c i) u v)
    (hx : newPart c s i u = x) (hy : newPart c s i v = y) : inherited D c s i x y :=
  .inr ⟨u,v,⟨fun p => ne (hx.symm.trans ((congrArg _ p).trans hy)),.inl e⟩,hx,hy⟩

private theorem forward {x y : Frame c (insert i s)} (ne : x ≠ y)
    (h : Wire D c x.val y.val ∨ ∃ j, x.val = B j ∧ y.val = A j) : inherited D c s i x y := by
  obtain ⟨x,hx⟩ := x
  obtain ⟨y,hy⟩ := y
  dsimp only at h
  rcases h with e | ⟨j,rfl,rfl⟩
  · cases e with
    | route _ _ arc => exact old_edge ne (.inl (.route _ _ arc)) trivial trivial
    | entrance j k v hk mark =>
      rcases Finset.mem_insert.mp hy.1 with rfl | hj
      · exact new_edge ne _ _ (.entrance _ _ hy.2 hk mark) rfl rfl
      · exact old_edge ne (.inl (.entrance _ _ _ hk mark)) trivial ⟨hj,hy.2⟩
    | exit j k v mark =>
      rcases Finset.mem_insert.mp hy.1 with rfl | hj
      · exact new_edge ne _ _ (.exit _ _ hy.2 mark) rfl rfl
      · exact old_edge ne (.inl (.exit _ _ _ mark)) trivial ⟨hj,hy.2⟩
    | tree j k u v p =>
      rcases Finset.mem_insert.mp hy.1 with rfl | hj
      · exact new_edge ne _ _ (.tree _ _ _ hx.2 hy.2 p) rfl rfl
      · exact old_edge ne (.inl (.tree _ _ _ _ p)) ⟨hj,hx.2⟩ ⟨hj,hy.2⟩
  · exact old_edge ne (.inr ⟨j,rfl,rfl⟩) trivial trivial

theorem edges (D : Geography.Input) (c : Fin D.n → Bool) (s : Finset (Fin D.n))
    (i : Fin D.n) (x y : Frame c (insert i s)) (h : (frame D c (insert i s)).Adj x y) :
    (∃ u v, (frame D c s).Adj u v ∧ oldPart c s i u = x ∧ oldPart c s i v = y) ∨
    (∃ u v, (siteGraph (lab c i)).Adj u v ∧ newPart c s i u = x ∧ newPart c s i v = y) := by
  rcases h.2 with a | b
  · exact forward h.1 a
  · rcases forward h.1.symm b with ⟨u,v,e,p,q⟩ | ⟨u,v,e,p,q⟩
    · exact .inl ⟨v,u,e.symm,q,p⟩
    · exact .inr ⟨v,u,e.symm,q,p⟩

end PAK.Geometry.Assembly
