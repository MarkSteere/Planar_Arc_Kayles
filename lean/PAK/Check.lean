import PAK.Root
namespace PAK.Tree
open Data

structure Tab where
  a : ℕ
  b : ℕ
  n : ℕ
  len : ℕ
  disp : ℕ
  words : ℕ

structure Cut where
  mask : ℕ
  ps : List ℕ

structure Cert where
  t : Tab
  edges : List Cut
  root : Cut
  marks : List (Option (Cut × Cut))
  up : ℕ
  rank : ℕ

def Tab.pos (t : Tab) (m : ℕ) : ℕ :=
  (((t.b * m) >>> 33) + ((t.disp >>> (16 * (((t.a * m) >>> 31) % t.len))) &&& 65535)) % t.n

def Tab.read (t : Tab) (i : ℕ) := (t.words >>> (48*i)) &&& 281474976710655
def Tab.get (t : Tab) (m : ℕ) := t.read (t.pos m)
def Tab.score (t : Tab) (m : ℕ) :=
  let w := t.get m
  if w >>> 5 == m then w &&& 15 else 16

def Tab.tag (t : Tab) (m : ℕ) := t.get m &&& 16 != 0

def sum (t : Tab) (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | m :: ms =>
    let v := t.score (s &&& m)
    let w := sum t s ms
    if v < 16 && w < 16 then v ^^^ w else 16

def retained (t : Tab) (s : ℕ) (c : Cut) :=
  t.tag (s &&& c.ps.headD 0)

def opt (t : Tab) (s : ℕ) (c : Cut) : ℕ :=
  if s &&& c.mask == c.mask then 2 ^ sum t s c.ps else 0

def menu (t : Tab) (s : ℕ) : List Cut → ℕ
  | [] => 0
  | c :: cs => opt t s c ||| menu t s cs

def keep (t : Tab) (s x : ℕ) (c : Cut) : Bool :=
  c.mask.testBit x || retained t s c

def close (t : Tab) (s x v : ℕ) (e : Cut) : Bool :=
  !(s &&& e.mask == e.mask) || decide (4 ≤ v ^^^ sum t s e.ps) || keep t s x e

def goodMex (f v : ℕ) : Bool :=
  decide (f < 65536) && (f &&& (2^(v+1)-1) == 2^v - 1)

def cell (c : Cert) (x h s v : ℕ) (tag : Bool) : Bool :=
  goodMex (menu c.t s c.edges) v &&
  (!tag || (decide (sum c.t s c.root.ps < 16) && (v ^^^ sum c.t s c.root.ps != h) &&
    c.edges.all (close c.t s x v)))

def checkOne (c : Cert) (x h i : ℕ) : Bool :=
  let w := c.t.read i
  cell c x h (w >>> 5) (w &&& 15) (w &&& 16 != 0)

/-- A bounded logical check of a contiguous range. -/
def checkRange (c : Cert) (x h a len : ℕ) : Bool :=
  (List.range len).all fun i => checkOne c x h (a+i)

def Cells (c : Cert) (x h a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → checkOne c x h i = true

theorem cell_range {c : Cert} {x h a b : ℕ}
    (hr : checkRange c x h a (b-a) = true) : Cells c x h a b := by
  intro i hi hb
  have hp := List.all_eq_true.mp hr (i-a) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hi] using hp

theorem join {c : Cert} {x h a b d : ℕ}
    (ha : Cells c x h a b) (hb : Cells c x h b d) : Cells c x h a d := by
  intro i hi hd
  rcases lt_or_ge i b with hl | hl
  · exact ha i hi hl
  · exact hb i hl hd

end PAK.Tree
