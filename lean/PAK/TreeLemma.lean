import PAK.Remnants
import PAK.Tables
import PAK.Distances

/-!
# The finite tree lemma, Planar Bipartite Arc Kayles v2.1.1, page 4

The first four assertions below are stated for the ordinary game on each
row's original vertex labels. The distance assertions are in PAK.Distances.
No premise about computed scores, table entries or search depth is needed.
-/
namespace PAK.Tree
open Data Lax783278.ArcKayles
variable {h q : ℕ} (hh : h = 4 ∨ h = 8) (hq : q < 16 ∧ q / 4 ≠ h / 4)

include hh hq

/-- Item 1. Intact tree, entrance offset and mark colors. -/
theorem intact :
    let r := row h q
    sg r (full r) = 12 ^^^ h ∧
    (12 ^^^ h) ^^^ sg r ((full r).erase r.x) = q ∧
    ∀ v, r.mark v → r.color v = r.color r.x := by
  let r := row h q
  have a := all_checked hh hq
  have eq := score_value a.base (checked_top a) a.small
  have rx := sum_value a.base (checked_top a) a.rp a.rs
  rw [a.rm, single, bits_top a.size] at rx
  rw [bits_top a.size] at eq
  exact ⟨eq.trans a.score, by rw [rx]; exact a.rx, fun _ hv => mark_color hh hq hv⟩

/-- Item 2. All internal edges, counting all detached pieces. -/
theorem internal {u v : ℕ} (move : (u,v) ∈ moves (graph (row h q)) (full (row h q))) :
    Exits.U h ((12 ^^^ h) ^^^ sg (row h q) (remove (full (row h q)) u v)) := by
  have a := all_checked hh hq
  rw [← bits_top a.size] at move
  obtain ⟨e,mem,live,mask⟩ := from_move a.base.edges move
  have lt := ((mex_spec (menu_ok a.base a.small)).1 e mem live).1
  have eq := sum_value a.base (checked_top a) (a.base.plans e mem) lt
  rw [mask, pair, bits_top a.size] at eq
  rw [eq]
  exact (a.edges e mem).2.2

omit hq in
/-- Item 3, including equality with the stated exit-offset table. -/
theorem exit {i j : Fin 4} {y : ℕ}
    (hy : (row h i.val).ys[j.val]? = some (some y)) :
    let r := row h i.val
    let d := (12 ^^^ h) ^^^ sg r ((full r).erase y)
    Exits.table h i j = some d ∧ Exits.U h d ∧
    (12 ^^^ h) ^^^ sg r (remove (full r) r.x y) = j.val := by
  have hi : i.val < 16 ∧ i.val / 4 ≠ h / 4 := by omega
  have a := all_checked hh hi
  obtain ⟨e,f,em,fm,pe,pf,_,se,sf,tab,joint⟩ := a.marks j y hy
  have eq := sum_value a.base (checked_top a) pe.1 se
  have eq' := sum_value a.base (checked_top a) pf sf
  rw [em, single, bits_top a.size] at eq
  rw [fm, pair, bits_top a.size] at eq'
  have same : (⟨i.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [same, ← eq] at tab
  rw [← eq'] at joint
  exact ⟨tab, Exits.shared_spec hh tab, joint⟩

theorem seen {d : Finset ℕ} (hd : Remnant h q d) :
    Seen (row h q) (data h q) d := by
  have len := (row_spec hh hq).2.2.2.2.1
  apply family_seen (all_checked hh hq) _ hd
  rw [len]
  split <;> decide

/-- The tagged list contains the entire inductively generated remnant family. -/
theorem coverage {d : Finset ℕ} (hd : Remnant h q d) : d ∈ listed (data h q).t :=
  seen_listed (all_checked hh hq) (seen hh hq hd)

/-- Item 4. The ordinary game is evaluated on the whole remaining forest. -/
theorem remnant {d : Finset ℕ} (hd : Remnant h q d) :
    let r := row h q
    sg r d < 16 ∧ sg r d ^^^ sg r (d.erase r.x) ≠ h ∧
    ∀ u v, (u,v) ∈ moves (graph r) d → sg r d ^^^ sg r (remove d u v) < 16 := by
  have a := all_checked hh hq
  obtain ⟨s,rfl,n⟩ := seen hh hq hd
  obtain ⟨lt,ne,_⟩ := node_info a n
  have eq := score_value a.base n.inside n.ok
  have rx := sum_value a.base n.inside a.rp lt
  rw [a.rm, single] at rx
  rw [← eq, ← rx] at ne
  have small := eq.symm ▸ n.ok
  refine ⟨small, ne, ?_⟩
  intro u v move
  obtain ⟨e,mem,live,mask⟩ := from_move a.base.edges move
  have valid := ((mex_spec (menu_ok a.base n.ok)).1 e mem live).1
  have f := sum_value a.base n.inside (a.base.plans e mem) valid
  rw [mask, pair] at f
  exact Nat.xor_lt_two_pow (n := 4) small (by rw [f]; exact valid)

end PAK.Tree
