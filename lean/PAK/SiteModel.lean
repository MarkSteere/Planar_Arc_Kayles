import PAK.Construction
import Lax68.StraightLineDrawings

/-! An ordinary site, including all private and shared copies, without routes. -/
namespace PAK.Geometry
open PAK.Data Lax68.StraightLineDrawings

abbrev SiteV (h : ℕ) := Unit ⊕ Unit ⊕ {p : Fin 38 × Fin 43 // p.2.val < (copy h p.1).n}
def sa (h : ℕ) : SiteV h := .inl ()
def sb (h : ℕ) : SiteV h := .inr (.inl ())
def sv (h : ℕ) (k : Fin 38) (v : Fin 43) (hv : v.val < (copy h k).n) : SiteV h :=
  .inr (.inr ⟨(k,v),hv⟩)

inductive SiteWire (h : ℕ) : SiteV h → SiteV h → Prop where
  | entrance (k : Fin 38) (v : Fin 43) (hv : v.val < (copy h k).n) (hk : k.val < 32)
      (mark : v.val = (copy h k).x) : SiteWire h (sa h) (sv h k v hv)
  | exit (k : Fin 38) (v : Fin 43) (hv : v.val < (copy h k).n)
      (mark : (24 ≤ k.val ∧ k.val < 32 ∧ some v.val ∈ (copy h k).ys) ∨
              (32 ≤ k.val ∧ v.val = (copy h k).x)) :
      SiteWire h (sb h) (sv h k v hv)
  | tree (k : Fin 38) (u v : Fin 43) (hu : u.val < (copy h k).n) (hv : v.val < (copy h k).n)
      (parent : (copy h k).link u.val v.val) :
      SiteWire h (sv h k u hu) (sv h k v hv)

def siteGraph (h : ℕ) := SimpleGraph.fromRel (SiteWire h)

def SiteDrawn (h : ℕ) : Prop :=
  ∃ f : StraightLineDrawing (siteGraph h), f.point (sa h) = (0,0) ∧
    f.point (sb h) = (1,0) ∧ ∀ x, x ≠ sa h → x ≠ sb h →
      0 < (f.point x).2 ∧ (f.point x).2 < (f.point x).1 ∧
        (f.point x).1 + (f.point x).2 < 1
end PAK.Geometry
