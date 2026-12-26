import Lax512824Proofs.GeoRoles.PrintVisitOrder
import Lax512824Proofs.GeoRoles.PrintCompare
import Lax512824Proofs.GeoRoles.LegOrder
import Lax512824Proofs.GeoRoles.Track

/-!
The two enumerations of a leg have exactly the same port pairs.
Their common strict rank order then gives equality as lists.
-/
namespace Lax512824Proofs.GeoRoles.PrinterProof
open Lax512824Proofs.GeoRoles.Printer Lax512824Proofs.GeoRoles.DrawingReview

private def direction (h : Bool) : Leg := if h then .horizontal else .vertical

private theorem port_mem_iff (f : Matrix) (o : Occ) (ho : o ∈ f.occurrences)
    (h : Bool) (p : Passage) :
    p ∈ (visitors f o h).map (port o h) ↔ p ∈ ports f o (direction h) := by
  have box (v u : Occ) :
      (⟨v,u⟩ : Box) ∈ f.diagram.boxes ↔
        v ∈ f.occurrences ∧ u ∈ f.occurrences ∧ crossing v u = true := by
    rw [box_iff]
    constructor
    · rintro ⟨hv, hu, lt⟩
      exact ⟨hv, hu, (s1 f v hv u hu).trans (decide_eq_true lt)⟩
    · rintro ⟨hv, hu, hc⟩
      rw [s1 f v hv u hu, crosses, decide_eq_true_iff] at hc
      exact ⟨hv, hu, hc⟩
  rw [List.mem_map]
  cases h <;> simp only [direction, Bool.false_eq_true, ↓reduceIte]
  · rw [(c2 f o ho p).2]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨hm, hc⟩ := (visitors_iff f o false t).mp ht
      exact ⟨⟨o,t⟩, (box o t).mpr ⟨ho,hm,hc⟩, rfl, rfl⟩
    · rintro ⟨⟨v,t⟩, ht, hv, rfl⟩
      change v = o at hv
      subst v
      exact ⟨t, (visitors_iff f o false t).mpr ((box o t).mp ht).2, rfl⟩
  · rw [(c2 f o ho p).1]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨hm, hc⟩ := (visitors_iff f o true t).mp ht
      exact ⟨⟨t,o⟩, (box t o).mpr ⟨hm,ho,hc⟩, rfl, rfl⟩
    · rintro ⟨⟨t,v⟩, ht, hv, rfl⟩
      change v = o at hv
      subst v
      obtain ⟨hm, _, hc⟩ := (box t o).mp ht
      exact ⟨t, (visitors_iff f o true t).mpr ⟨hm,hc⟩, rfl⟩

private theorem equal_in_order {xs ys : List Passage} (fw : Bool) (k : Passage → Nat)
    (hx : xs.Pairwise (fun p q => precedes fw (k p) (k q)))
    (hy : ys.Pairwise (fun p q => precedes fw (k p) (k q)))
    (hm : ∀ p, p ∈ xs ↔ p ∈ ys) : xs = ys := by
  have asymm {i j : Nat} (a : precedes fw i j) (b : precedes fw j i) : False := by
    cases fw
    · exact Nat.lt_asymm a b
    · exact Nat.lt_asymm a b
  have ne {p q : Passage} (a : precedes fw (k p) (k q)) : p ≠ q := by
    rintro rfl
    exact asymm a a
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ a b => (asymm a b).elim) hx hy
  exact (List.perm_ext_iff_of_nodup (hx.imp ne) (hy.imp ne)).mpr hm

theorem s2 (f : Matrix) (o : Occ) (ho : o ∈ f.occurrences) (h : Bool) :
    (visitors f o h).map (port o h) = rankPorts f o h := by
  have ref : rankPorts f o h = ports f o (direction h) := by cases h <;> rfl
  rw [ref]
  refine equal_in_order _ _ ?_ (port_order f o (direction h)) (port_mem_iff f o ho h)
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (visitors_sorted f o ho h)
  intro t u ht hu a
  have lt := (ahead_iff f ho (visitors_mem f o h ht) (visitors_mem f o h hu) h).mp a
  cases h <;> exact lt

end Lax512824Proofs.GeoRoles.PrinterProof
