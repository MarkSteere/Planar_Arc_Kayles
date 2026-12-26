import Lax512824Proofs.GeoRoles.Neighbors
import Lax512824Proofs.GeoRoles.BasePoints

/-! An edge and an off-base point can be separated by using one of
the point's two incident edges. The neighbors have the same color,
so they cannot be the two ends of the original edge. -/
namespace Lax512824Proofs.GeoRoles.DrawingReview

def EdgesClear (f : Matrix) : Prop :=
  ∀ x y z t, (x,y) ∈ f.diagram.arcs → (z,t) ∈ f.diagram.arcs →
    Separate x y z t → Apart f.order x y z t

def BasesClear (f : Matrix) : Prop :=
  ∀ x y b, (x,y) ∈ f.diagram.arcs → b ∈ f.order →
    x ≠ br b → y ≠ br b → Apart f.order x y (br b) (br b)

def PointsClear (f : Matrix) : Prop :=
  ∀ x y z, (x,y) ∈ f.diagram.arcs → z ∈ f.diagram.roles →
    x ≠ z → y ≠ z → Apart f.order x y z z

variable {f : Matrix} {x y z t : Role}

private theorem base_mem {b : Base} (hb : br b ∈ f.diagram.roles) : b ∈ f.order := by
  simpa [Diagram.roles, br, boxRoles, Matrix.diagram] using hb

private theorem adj_colors (h : (z,t) ∈ f.diagram.arcs ∨ (t,z) ∈ f.diagram.arcs) :
    z.square ≠ t.square :=
  h.elim (f.arc_colors _) (fun ht => Ne.symm (f.arc_colors _ ht))

private theorem same_bool {a b c : Bool} (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem free_neighbor (hxy : (x,y) ∈ f.diagram.arcs)
    (hz : z ∈ f.diagram.roles) (h : ∀ b, z ≠ br b) :
    ∃ v, ((z,v) ∈ f.diagram.arcs ∨ (v,z) ∈ f.diagram.arcs) ∧ x ≠ v ∧ y ≠ v := by
  obtain ⟨u,v,huv,hu,hv⟩ := n1 f z hz h
  have hc := same_bool (adj_colors hu) (adj_colors hv)
  have hn : x.square ≠ y.square := f.arc_colors _ hxy
  by_cases hxu : x = u
  · subst x
    exact ⟨v,hv,huv,fun e => hn (e.symm ▸ hc)⟩
  by_cases hyu : y = u
  · subst y
    exact ⟨v,hv,fun e => hn (e.symm ▸ hc.symm),huv⟩
  exact ⟨u,hu,hxu,hyu⟩

theorem clear_points (e : EdgesClear f) (b : BasesClear f) : PointsClear f := by
  intro x y z hxy hz hx hy
  by_cases h : ∃ a, z = br a
  · obtain ⟨a,rfl⟩ := h
    exact b x y a hxy (base_mem hz) hx hy
  obtain ⟨v,hv,hxv,hyv⟩ := free_neighbor hxy hz (fun a he => h ⟨a,he⟩)
  rcases hv with h' | h'
  · obtain ⟨u,w,h₁,_,h₂,_⟩ := e x y z v hxy h' ⟨hx,hxv,hy,hyv⟩
    exact ⟨u,w,h₁,h₁,h₂,h₂⟩
  · obtain ⟨u,w,_,h₁,_,h₂⟩ := e x y v z hxy h' ⟨hxv,hx,hyv,hy⟩
    exact ⟨u,w,h₁,h₁,h₂,h₂⟩

/-- Choose an edge at x whose other endpoint is not y. Separation from y
excludes equality of their points, without assuming global injectivity. -/
private theorem off_base_inj (p : PointsClear f)
    (hx : x ∈ f.diagram.roles) (hy : y ∈ f.diagram.roles) (h : ∀ b, x ≠ br b)
    (he : x.point f.order = y.point f.order) : x = y := by
  by_cases hxy : x = y
  · exact hxy
  obtain ⟨u,v,huv,hu,hv⟩ := n1 f x hx h
  have aux (w : Role) (hw : (x,w) ∈ f.diagram.arcs ∨ (w,x) ∈ f.diagram.arcs)
      (hwy : w ≠ y) : False := by
    rcases hw with hw | hw
    · obtain ⟨a,b,h₁,_⟩ := p x w y hw hy hxy hwy
      rw [he] at h₁
      exact (Int.lt_irrefl _) h₁
    · obtain ⟨a,b,_,_,h₁,_⟩ := p w x y hw hy hwy hxy
      rw [he] at h₁
      exact (Int.lt_irrefl _) h₁
  by_cases huy : u = y
  · exact (aux v hv (huy ▸ Ne.symm huv)).elim
  exact (aux u hu huy).elim

theorem draw_inj (p : PointsClear f) {x y : Role}
    (hx : x ∈ f.diagram.roles) (hy : y ∈ f.diagram.roles)
    (he : x.point f.order = y.point f.order) : x = y := by
  by_cases h : ∃ a, x = br a
  · by_cases k : ∃ b, y = br b
    · obtain ⟨a,rfl⟩ := h
      obtain ⟨b,rfl⟩ := k
      exact congrArg br (base_inj (base_mem hx) (base_mem hy) he)
    · exact (off_base_inj p hy hx (fun a ha => k ⟨a,ha⟩) he.symm).symm
  exact off_base_inj p hx hy (fun a ha => h ⟨a,ha⟩) he

end Lax512824Proofs.GeoRoles.DrawingReview
