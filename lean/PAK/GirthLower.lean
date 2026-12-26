import PAK.GirthLowerCycle
import PAK.Passage

/-! A short post-to-post trail preserves phase if it uses just external
edges. In a trail of length less than ten, each passage in a tree changes
phase and costs at least six edges, so a closed trail cannot use one. -/
namespace PAK.ShortCycle
open Lax366914 PAK.Construction PAK.Passage PAK.Core SimpleGraph
open scoped Classical

variable {D : Geography.Input} {c : Fin D.n → Bool}
local notation "S" => {u : Vertex D.n // u ∈ live D c}
local notation "G" => boardGraph D c

/-- Cut a walk ending at a post at its first visit to any post. -/
private theorem cut {u y : S} (p : (G).Walk u y) (hy : IsPost y.val) :
    ∃ (z : S) (q : (G).Walk u z) (r : (G).Walk z y),
      p = q.append r ∧ IsPost z.val ∧ ∀ v ∈ q.support, IsPost v.val → v = z := by
  induction p with
  | nil => exact ⟨_,.nil,.nil,rfl,hy,by simp⟩
  | @cons a b d e w ih =>
    by_cases ha : IsPost a.val
    · exact ⟨a,.nil,.cons e w,rfl,ha,by simp⟩
    obtain ⟨z,q,r,rfl,hz,first⟩ := ih hy
    refine ⟨z,.cons e q,r,rfl,hz,?_⟩
    intro v hv post
    rcases List.mem_cons.mp hv with eq|h
    · exact (ha (eq ▸ post)).elim
    · exact first v h post

private theorem stays {x y : S} (hc : Geography.Bipartition D c)
    (p : (G).Walk x y) (hx : IsPost x.val) (hy : IsPost y.val)
    (ht : p.IsTrail) (len : p.length < 6) : phase c x.val = phase c y.val := by
  induction p with
  | nil => rfl
  | @cons x u y e w ih =>
    by_cases hu : IsPost u.val
    · rw [Walk.length_cons] at len
      exact (same_phase hc hx hu e).trans (ih hu hy ht.of_cons (by omega))
    obtain ⟨z,q,r,rfl,hz,first⟩ := cut w hy
    rw [← Walk.cons_append] at ht len
    rw [Walk.length_append] at len
    rcases passage e q hx hz hu first ht.of_append_left with lb|⟨_,lb⟩ <;> omega

/-- A trail shorter than ten between posts of the same phase consists
entirely of posts. The first internal passage would require a second. -/
theorem only_posts {x y : S} (hc : Geography.Bipartition D c)
    (p : (G).Walk x y) (hx : IsPost x.val) (hy : IsPost y.val)
    (ht : p.IsTrail) (len : p.length < 10) (same : phase c x.val = phase c y.val) :
    ∀ v ∈ p.support, IsPost v.val := by
  induction p with
  | nil => simpa
  | @cons x u y e w ih =>
    by_cases hu : IsPost u.val
    · rw [Walk.length_cons] at len
      have eq := (same_phase hc hx hu e).symm.trans same
      have tail := ih hu hy ht.of_cons (by omega) eq
      exact fun v hv => (List.mem_cons.mp hv).elim (fun eq => eq.symm ▸ hx) (tail v)
    obtain ⟨z,q,r,rfl,hz,first⟩ := cut w hy
    rw [← Walk.cons_append] at ht len
    rw [Walk.length_append] at len
    rcases passage e q hx hz hu first ht.of_append_left with lb|⟨flip,lb⟩
    · omega
    have eq := stays hc r hz hy ht.of_append_right (by omega)
    exact (flip (same.trans eq.symm)).elim

end PAK.ShortCycle

namespace PAK.Core
open Lax366914 PAK.Construction PAK.ShortCycle SimpleGraph
open scoped Classical

/-- Page 9. Once the external post graph is ranked, no cycle of the
actual unpadded board can have fewer than ten edges. -/
theorem board_girth_lower (D : Geography.Input) (c : Fin D.n → Bool)
    (hc : Geography.Bipartition D c) (hr : External.Ranked (External.graph D)) :
    10 ≤ (boardGraph D c).egirth := by
  apply SimpleGraph.le_egirth.mpr
  intro a p hp
  change (↑(10 : ℕ) : ℕ∞) ≤ ↑p.length
  apply ENat.natCast_le_natCast.mpr
  by_contra! short
  obtain ⟨x,mx,post⟩ := hits_post hp
  let q := p.rotate x mx
  have hq : q.IsCycle := hp.rotate mx
  have len : q.length < 10 := by simpa [q] using short
  exact needs_limb hr hq (only_posts hc q post post hq.isCircuit.isTrail len rfl)

end PAK.Core
