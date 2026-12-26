import Lax512824Proofs.GeoRoles.WinDefs
import Lax783278Proofs.ByskovPolynomial

/-! The two choices in one signed-CNF round are consecutive variable choices
in the role game. The player trying to falsify a row chooses the first. -/
namespace Lax512824Proofs.GeoRoles.WinnerReview

open Lax783278Proofs Byskov

private def signedMatrix {r : Nat} (F : SignedCNF r) : Matrix :=
  ⟨r, F.length, (matrixFormula F).clauses.flatMap clauseBits⟩

private theorem parse_signed {r : Nat} (F : SignedCNF r) :
    parse (signedWord F) = some (signedMatrix F) := by
  obtain ⟨hn, hm, hb, hv⟩ := header_of_parse (parseFormula_word (matrixFormula F))
  change inputVars (signedWord F) = 4 * r at hn
  change inputClauses (signedWord F) = (matrixFormula F).clauses.length at hm
  change inputMatrix (signedWord F) = _ at hb
  change ValidHeader (signedWord F) at hv
  have hp : inputVars (signedWord F) % 4 = 0 := by omega
  unfold parse
  rw [if_pos ⟨hv.1, hv.2.1, hv.2.2, hp⟩]
  change some (Matrix.mk (inputVars (signedWord F) / 4) (inputClauses (signedWord F))
    (inputMatrix (signedWord F))) = _
  rw [hn, hm, hb]
  simp [matrixFormula, signedMatrix]

private theorem row_signed {r : Nat} (F : SignedCNF r) (i : Fin F.length) (o : Occ) :
    o ∈ (signedMatrix F).row i.val ↔ ∃ l ∈ F[i], o = ⟨i.val, l.index.val⟩ := by
  have bit (j : Fin (4*r)) :
      (signedMatrix F).bits[i.val * (4*r) + j.val]?.getD false = true ↔
      ∃ l ∈ F[i], l.index = j := by
    have he := clausesBits_get (matrixFormula F).clauses
      ⟨i.val, by simp [matrixFormula]⟩ j
    have he' : (signedMatrix F).bits[i.val * (4*r) + j.val]? =
        some (decide (j ∈ F[i.val].image SignedLiteral.index)) := by
      rw [← List.getElem_map (Finset.image SignedLiteral.index) (l := F) (i := i.val) (h := by simp)]
      exact he
    rw [he']
    simp
  constructor
  · intro ho
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho
    obtain ⟨hr, hb⟩ := List.mem_filter.mp hj
    obtain ⟨l, hl, he⟩ := (bit ⟨j, List.mem_range.mp hr⟩).mp hb
    exact ⟨l, hl, congrArg (fun k => Occ.mk i.val k.val) he.symm⟩
  · rintro ⟨l, hl, rfl⟩
    exact List.mem_map.mpr ⟨l.index.val,
      List.mem_filter.mpr ⟨List.mem_range.mpr l.index.isLt,
        (bit l.index).mpr ⟨l, hl, rfl⟩⟩, rfl⟩

private def paired (r : Nat) (a : Nat → Bool) : Assignment r :=
  fun i => (a (2 * i.val), a (2 * i.val + 1))

private theorem truth_signed {r : Nat} (a : Nat → Bool) (l : SignedLiteral r) (j : Nat) :
    truth a ⟨j, l.index.val⟩ ↔ l.value (paired r a) = true := by
  rcases l with ⟨i, x, p⟩
  cases x <;> cases p <;> simp [truth, SignedLiteral.index, SignedLiteral.value, paired,
    Nat.add_mod, Nat.mul_mod]
  all_goals
    congr 2
    omega

private theorem satisfied_iff {r : Nat} (F : SignedCNF r) (a : Nat → Bool) :
    F.Satisfied (paired r a) ↔ ¬ falsified (signedMatrix F) a := by
  constructor
  · rintro h ⟨j, hj, bad⟩
    let i : Fin F.length := ⟨j, hj⟩
    obtain ⟨l, hl, ht⟩ := h F[i] (List.getElem_mem i.isLt)
    exact bad _ ((row_signed F i _).mpr ⟨l, hl, rfl⟩) ((truth_signed a l j).mpr ht)
  · intro h C hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    let i : Fin F.length := ⟨j, hj⟩
    by_contra hn
    apply h
    refine ⟨j, hj, ?_⟩
    intro o ho ht
    obtain ⟨l, hl, rfl⟩ := (row_signed F i o).mp ho
    exact hn ⟨l, hl, (truth_signed a l j).mp ht⟩

private theorem paired_update {r : Nat} (i : Fin r) (a : Nat → Bool) (b c : Bool) :
    Function.update (paired r a) i (b,c) =
      paired r (fun u => if u = 2*i.val+1 then c else if u = 2*i.val then b else a u) := by
  funext j
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    simp [paired]
  · rw [Function.update_of_ne h]
    have : j.val ≠ i.val := fun e => h (Fin.ext e)
    simp only [paired, if_neg (show 2*j.val ≠ 2*i.val+1 by omega),
      if_neg (show 2*j.val ≠ 2*i.val by omega),
      if_neg (show 2*j.val+1 ≠ 2*i.val+1 by omega),
      if_neg (show 2*j.val+1 ≠ 2*i.val by omega)]

private theorem rounds_iff {r : Nat} (F : SignedCNF r) (k v : Nat) (hv : v+k = r)
    (a : Nat → Bool) :
    F.TruthFrom ((List.finRange r).drop v) (paired r a) ↔
      ¬ refutes (signedMatrix F) (2*k) (2*v) a := by
  induction k generalizing v a with
  | zero =>
    have : v = r := by omega
    subst v
    rw [List.drop_eq_nil_of_le (by simp)]
    exact satisfied_iff F a
  | succ k ih =>
    let i : Fin r := ⟨v, by omega⟩
    have hd : (List.finRange r).drop v = i :: (List.finRange r).drop (v+1) := by
      rw [List.drop_eq_getElem_cons (by simp [show v < r by omega]), List.getElem_finRange]
      rfl
    rw [hd, SignedCNF.TruthFrom, Nat.mul_succ, refutes, if_pos (by omega), not_exists]
    apply forall_congr'
    intro b
    rw [refutes, if_neg (by omega), not_forall]
    apply exists_congr
    intro c
    rw [paired_update]
    have h := ih (v+1) (by omega)
      (fun u => if u = 2*i.val+1 then c else if u = 2*i.val then b else a u)
    rw [show 2*(v+1) = 2*v+1+1 by omega] at h
    exact h

theorem signed_truth (r : Nat) (F : SignedCNF r) :
    ∃ f : Matrix, parse (signedWord F) = some f ∧
      (F.True ↔ ¬ refutes f (2*f.rounds) 0 (fun _ => false)) := by
  refine ⟨signedMatrix F, parse_signed F, ?_⟩
  have h := rounds_iff F r 0 (Nat.zero_add r) (fun _ => false)
  rw [List.drop_zero] at h
  exact h

end Lax512824Proofs.GeoRoles.WinnerReview
