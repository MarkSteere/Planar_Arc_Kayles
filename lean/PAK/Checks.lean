import PAK.Forest

/-! Checks on the actual input tree and the proposed partitions.
They are separate from the larger table scan so that small changes
in the statements do not require regenerating the table proofs. -/
namespace PAK.Tree
open Data

def rootedCut (r : Row) (c : Cert) (e : Cut) : Bool :=
  partsOK r e.ps (rest r e.mask) &&
    (e.mask.testBit r.x ||
      ((e.ps.headD 0).testBit r.x && rootOK r c.up c.rank (e.ps.headD 0)))

def edgeOK (r : Row) (c : Cert) (h : ℕ) (e : Cut) : Bool :=
  rootedCut r c e && keep c.t (top r) r.x e &&
    decide (Exits.U h ((12 ^^^ h) ^^^ sum c.t (top r) e.ps))

def markPair (r : Row) (c : Cert) (h q : ℕ) (j : Fin 4)
    (y : ℕ) (e f : Cut) : Bool :=
  e.mask == 2^y && f.mask == (2^r.x ||| 2^y) &&
  rootedCut r c e && partsOK r f.ps (rest r f.mask) &&
  keep c.t (top r) r.x e &&
  decide (sum c.t (top r) e.ps < 16) && decide (sum c.t (top r) f.ps < 16) &&
  Exits.table h ⟨q % 4, Nat.mod_lt _ (by decide)⟩ j ==
    some ((12 ^^^ h) ^^^ sum c.t (top r) e.ps) &&
  ((12 ^^^ h) ^^^ sum c.t (top r) f.ps) == j.val

def markOK (r : Row) (c : Cert) (h q : ℕ) (j : Fin 4) : Bool :=
  match r.ys[j.val]?, c.marks[j.val]? with
  | some (some y), some (some (e,f)) => markPair r c h q j y e f
  | some (some _), _ => false
  | _, _ => true

def validate (r : Row) (c : Cert) (h q : ℕ) : Bool :=
  decide (0 < c.t.n) &&
  (c.edges.map Cut.mask == edgeMasks r) &&
  rootOK r c.up c.rank (top r) &&
  (c.t.score (top r) == (12 ^^^ h)) &&
  (c.root.mask == 2^r.x) &&
  partsOK r c.root.ps (rest r c.root.mask) &&
  decide (sum c.t (top r) c.root.ps < 16) &&
  (((12 ^^^ h) ^^^ sum c.t (top r) c.root.ps) == q) &&
  c.edges.all (edgeOK r c h) &&
  (List.finRange 4).all (markOK r c h q)

end PAK.Tree
