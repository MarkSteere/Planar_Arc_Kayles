import PAK.AssembleMaps

/-! The site statement of checkpoint 3 follows by restricting a drawing
of an ordinary site. This also handles the absent entrance at the start. -/
namespace PAK.SiteDraft
open Lax366914 PAK.Construction Lax68.StraightLineDrawings
open scoped Classical

def home {n : ℕ} : Vertex n → Fin n
  | .inl i => i
  | .inr (.inl i) => i
  | .inr (.inr (i,_,_)) => i

abbrev LocalVertex (D : Geography.Input) (c : Fin D.n → Bool) (i : Fin D.n) :=
  {v : Vertex D.n // v ∈ live D c ∧ home v = i}

def localGraph (D : Geography.Input) (c : Fin D.n → Bool) (i : Fin D.n) :
    SimpleGraph (LocalVertex D c i) where
  Adj u v := (graph D c).Adj u.val v.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- In the normalized triangle the base joins the two post locations.
At the start the entrance location is unused. Scaling and affine placement
will allow any nondegenerate triangle in the eventual drawing. -/
def siteStatement : Prop :=
  ∀ (D : Geography.Input) (c : Fin D.n → Bool), Geography.Bipartition D c →
    ∀ i, ∃ d : StraightLineDrawing (localGraph D c i),
      ∀ v, (v.val = A i → d.point v = (0,0)) ∧
           (v.val = B i → d.point v = (1,0)) ∧
           (v.val ≠ A i → v.val ≠ B i →
            0 < (d.point v).2 ∧ (d.point v).2 < (d.point v).1 ∧
            (d.point v).1 + (d.point v).2 < 1)

open PAK.Geometry PAK.Geometry.Assembly

variable {D : Geography.Input} {c : Fin D.n → Bool} {i : Fin D.n}

private theorem local_rep (v : LocalVertex D c i) :
    ∃ y : SiteV (lab c i), locate c i y = v.val := by
  obtain ⟨a,h,w⟩ := v
  have p := (Finset.mem_filter.mp h).2
  rcases a with j | j | ⟨j,k,u⟩
  · change j = i at w
    subst j
    exact ⟨sa _,rfl⟩
  · change j = i at w
    subst j
    exact ⟨sb _,rfl⟩
  · change j = i at w
    subst j
    exact ⟨sv _ k u p.2,rfl⟩

private theorem local_edge (hc : Geography.Bipartition D c) (x y : LocalVertex D c i)
    (e : Wire D c x.val y.val) :
    ∃ u v : SiteV (lab c i), SiteWire (lab c i) u v ∧
      locate c i u = x.val ∧ locate c i v = y.val := by
  obtain ⟨x,hx,ix⟩ := x
  obtain ⟨y,hy,iy⟩ := y
  have px := (Finset.mem_filter.mp hx).2
  have py := (Finset.mem_filter.mp hy).2
  dsimp only at e ⊢
  cases e with
  | route j l a =>
    change j = i at ix
    change l = i at iy
    exact (hc j l a (congrArg c (ix.trans iy.symm))).elim
  | entrance j k u hk m =>
    change j = i at ix
    subst j
    exact ⟨_,_,.entrance _ _ py.2 hk m,rfl,rfl⟩
  | exit j k u m =>
    change j = i at ix
    subst j
    exact ⟨_,_,.exit _ _ py.2 m,rfl,rfl⟩
  | tree j k u v p =>
    change j = i at ix
    subst j
    exact ⟨_,_,.tree _ _ _ px.2 py.2 p,rfl,rfl⟩

/-- Exact local geometry interface for all ordinary and initial sites. -/
theorem from_ordinary (sites : ∀ h, h = 4 ∨ h = 8 → SiteDrawn h) : siteStatement := by
  intro D c hc i
  obtain ⟨p,pa,pb,bound⟩ := sites _ (label_cases c i)
  choose f hf using local_rep (D := D) (c := c) (i := i)
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    rw [← hf x,← hf y,h]
  have map (x y : LocalVertex D c i) (e : Wire D c x.val y.val) :
      SiteWire (lab c i) (f x) (f y) := by
    obtain ⟨u,v,wire,hx,hy⟩ := local_edge hc x y e
    rw [locate_inj c i ((hf x).trans hx.symm),locate_inj c i ((hf y).trans hy.symm)]
    exact wire
  have adj : ∀ ⦃x y⦄, (localGraph D c i).Adj x y → (siteGraph (lab c i)).Adj (f x) (f y) := by
    intro x y e
    exact ⟨inj.ne e.ne,e.2.imp (map _ _) (map _ _)⟩
  refine ⟨drawVia p f inj adj,?_⟩
  intro v
  have a : f v = sa (lab c i) ↔ v.val = A i :=
    ⟨fun h => (hf v).symm.trans (congrArg (locate c i) h),
      fun h => locate_inj c i ((hf v).trans h)⟩
  have b : f v = sb (lab c i) ↔ v.val = B i :=
    ⟨fun h => (hf v).symm.trans (congrArg (locate c i) h),
      fun h => locate_inj c i ((hf v).trans h)⟩
  exact ⟨fun h => (congrArg p.point (a.mpr h)).trans pa,
    fun h => (congrArg p.point (b.mpr h)).trans pb,
    fun na nb => bound (f v) (fun h => na (a.mp h)) (fun h => nb (b.mp h))⟩

end PAK.SiteDraft
