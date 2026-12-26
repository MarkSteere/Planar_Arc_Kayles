import Lax434930Proofs.InclusionAux.TimeHelpers.BoundedCode

/-!
A closed streaming program that computes the word specified by `GeoRoles.Printer.word`.
The only input of the running program is a word. The functions here build
one finite Code tree. A continuation describes what to emit for a visited
item, with the variables of its caller renamed past the new counters.
-/
namespace Lax512824Proofs.GeoStream
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming

variable {I J : Type}

/-- The matrix, the two unary dimensions, the number of variables, and
a table of the parities of column indices. -/
structure Fields (I : Type) where
  bits : I
  rows : I
  width : I
  vars : I
  parity : I

def Fields.up (f : Fields I) (r : I → J) : Fields J :=
  ⟨r f.bits, r f.rows, r f.width, r f.vars, r f.parity⟩

def zero : Number I := .constant 0
def succN (n : Number I) : Number I := n.add (.constant 1)
def twice (n : Number I) : Number I := n.add n

def alt (c t e : Test I) : Test I := (c.and t).or (c.not.and e)

def blank : Code I := .literal []
def one (t : Test I) : Code I := t.code
def guardOut (t : Test I) (p : Code I) : Code I := .when t p blank

def join (xs : List (Code I)) : Code I := xs.foldr Code.append blank

/-- The counter is the length of the innermost bound word. -/
def scan (bound : I) (back : Bool) (body : Number (Option I) → Code (Option I)) : Code I :=
  let i : Number (Option I) := .length none
  .forRange bound (body (if back then (Number.length (some bound)).sub (succN i) else i))

def anyIndex (bound : I) (body : Number (Option I) → Test (Option I)) : Test I :=
  Test.exists (.length bound) (body (.length none))

def bitAt (f : Fields I) (j c : Number I) : Test I :=
  Test.input f.bits ((j.mul (.length f.width)).add c)

def oddAt (f : Fields I) (c : Number I) : Test I := Test.input f.parity c

structure Cell (I : Type) where
  row : Number I
  col : Number I

def Cell.up (o : Cell I) (r : I → J) : Cell J := ⟨o.row.rename r, o.col.rename r⟩
def same (o t : Cell I) : Test I := (Test.eq o.row t.row).and (Test.eq o.col t.col)

def lex (i j k l : Number I) : Test I :=
  (Test.lt i k).or ((Test.eq i k).and (Test.lt j l))

def rowFirst (o t : Cell I) : Test I := lex o.row o.col t.row t.col
def colFirst (o t : Cell I) : Test I := lex o.col o.row t.col t.row

/-- For equal signs compare the two ends in their respective orders.
For unlike signs only a positive vertical and a negative horizontal can meet. -/
def cross (f : Fields I) (v h : Cell I) : Test I :=
  let pv := oddAt f v.col
  let ph := oddAt f h.col
  alt pv (alt ph ((colFirst v h).and (rowFirst v h)) (rowFirst h v))
    (ph.not.and ((rowFirst v h).and (colFirst h v)))

abbrev Stream (I : Type) (X : Type → Type 1) :=
  (∀ {K : Type}, (I → K) → X K → Code K) → Code I

def column (v : Number I) (pos : Bool) : Number I :=
  if pos then succN (twice v) else twice v

def hasRow (f : Fields I) (c : Number I) : Test I :=
  anyIndex f.rows fun j => bitAt (f.up some) j (c.rename some)

def hasCol (f : Fields I) (j : Number I) : Test I :=
  anyIndex f.width fun c => bitAt (f.up some) (j.rename some) c

def earlierRow (f : Fields I) (o : Cell I) : Test I :=
  anyIndex f.rows fun j =>
    (Test.lt j (o.row.rename some)).and (bitAt (f.up some) j (o.col.rename some))

def earlierCol (f : Fields I) (o : Cell I) : Test I :=
  anyIndex f.width fun c =>
    (Test.lt c (o.col.rename some)).and (bitAt (f.up some) (o.row.rename some) c)

def rowBetween (f : Fields I) (o t : Cell I) : Test I :=
  anyIndex f.rows fun j =>
    ((Test.lt (o.row.rename some) j).and (Test.lt j (t.row.rename some))).and
      (bitAt (f.up some) j (o.col.rename some))

def colBetween (f : Fields I) (o t : Cell I) : Test I :=
  anyIndex f.width fun c =>
    ((Test.lt (o.col.rename some) c).and (Test.lt c (t.col.rename some))).and
      (bitAt (f.up some) (o.row.rename some) c)

def laterRow (f : Fields I) (o : Cell I) : Test I :=
  anyIndex f.rows fun j =>
    (Test.lt (o.row.rename some) j).and (bitAt (f.up some) j (o.col.rename some))

def rows (f : Fields I) (back : Bool) (c : Number I) : Stream I Cell :=
  fun k => scan f.rows back fun j =>
    let t : Cell (Option I) := ⟨j,c.rename some⟩
    guardOut (bitAt (f.up some) t.row t.col) (k some t)

def cols (f : Fields I) (back : Bool) (j : Number I) : Stream I Cell :=
  fun k => scan f.width back fun c =>
    let t : Cell (Option I) := ⟨j.rename some,c⟩
    guardOut (bitAt (f.up some) t.row t.col) (k some t)

def cells (f : Fields I) (byCol back : Bool) : Stream I Cell :=
  fun k =>
    if byCol then scan f.width back fun c =>
      rows (f.up some) back c fun r t => k (r ∘ some) t
    else scan f.rows back fun j =>
      cols (f.up some) back j fun r t => k (r ∘ some) t

/- The base graph. Branch signs are fixed by the two calls to side. -/
inductive Node (I : Type) where
  | fork (v : Number I)
  | merge (v : Number I)
  | lead (v : Number I) (pos : Bool)
  | spare (v : Number I) (pos : Bool)
  | marker (o : Cell I)
  | between (o : Cell I)
  | bridge (v : Number I)
  | clause (j : Number I)
  | skipClause (j : Number I)
  | pick (o : Cell I)
  | skipLiteral (o : Cell I)
  | empty (j : Number I)

def Node.up (r : I → J) : Node I → Node J
  | .fork v => .fork (v.rename r)
  | .merge v => .merge (v.rename r)
  | .lead v p => .lead (v.rename r) p
  | .spare v p => .spare (v.rename r) p
  | .marker o => .marker (o.up r)
  | .between o => .between (o.up r)
  | .bridge v => .bridge (v.rename r)
  | .clause j => .clause (j.rename r)
  | .skipClause j => .skipClause (j.rename r)
  | .pick o => .pick (o.up r)
  | .skipLiteral o => .skipLiteral (o.up r)
  | .empty j => .empty (j.rename r)

def side (f : Fields I) (v : Number I) (pos back : Bool) : Stream I Node :=
  fun k =>
    let c := column v pos
    let lead := guardOut (oddAt f v) (k id (.lead v pos))
    let body := Code.when (hasRow f c)
      (rows f back c fun r o =>
        let d := guardOut (earlierRow (f.up r) o) (k r (.between o))
        let m := k r (.marker o)
        if back then m.append d else d.append m)
      (k id (.spare v pos))
    if back then body.append lead else lead.append body

def choices (f : Fields I) (j : Number I) : Stream I Node :=
  fun k => Code.when (hasCol f j)
    (cols f false j fun r o =>
      (guardOut (earlierCol (f.up r) o) (k r (.skipLiteral o))).append (k r (.pick o)))
    (k id (.empty j))

def base (f : Fields I) : Stream I Node :=
  fun k =>
    let front := scan f.vars false fun v =>
      let g := f.up some
      join [k some (.fork v), side g v true false (fun r x => k (r ∘ some) x),
        k some (.merge v), guardOut (oddAt g v) (k some (.bridge v))]
    let selectors := Code.when (Test.eq (.length f.rows) zero) (k id (.clause zero))
      (scan f.rows false fun j =>
        let g := f.up some
        join [k some (.clause j), choices g j (fun r x => k (r ∘ some) x),
          guardOut (Test.lt (succN j) (.length g.rows)) (k some (.skipClause j))])
    let tail := scan f.vars true fun v =>
      side (f.up some) v false true (fun r x => k (r ∘ some) x)
    join [front, selectors, tail]

def firstSquare (f : Fields I) (v : Number I) (p : Bool) : Node I → Test I
  | .spare u q => if p == q then Test.eq v u else .constant false
  | .marker o => (Test.eq (column v p) o.col).and (earlierRow f o).not
  | _ => .constant false

def following (f : Fields I) (v : Number I) : Node I → Test I
  | .fork u => (Test.lt (succN v) (.length f.vars)).and (Test.eq u (succN v))
  | .clause j => (Test.lt (succN v) (.length f.vars)).not.and (Test.eq j zero)
  | _ => .constant false

def baseEdge (f : Fields I) : Node I → Node I → Test I
  | .fork v, .lead u _ => Test.eq v u
  | .fork v, b => (oddAt f v).not.and ((firstSquare f v true b).or (firstSquare f v false b))
  | .lead v p, b => firstSquare f v p b
  | .spare v _, .merge u => Test.eq v u
  | .marker o, .between t =>
    ((Test.eq o.col t.col).and (Test.lt o.row t.row)).and (rowBetween f o t).not
  | .between t, .marker o => same t o
  | .marker o, .merge v =>
    ((Test.eq o.col (twice v)).or (Test.eq o.col (succN (twice v)))).and (laterRow f o).not
  | .merge v, .bridge u => (oddAt f v).and (Test.eq u v)
  | .merge v, b => (oddAt f v).not.and (following f v b)
  | .bridge v, b => following f v b
  | .clause j, .empty k => Test.eq j k
  | .clause j, .pick o => (Test.eq j o.row).and (earlierCol f o).not
  | .clause j, .skipClause k => Test.eq j k
  | .skipClause j, .clause k => Test.eq (succN j) k
  | .pick o, .skipLiteral t =>
    ((Test.eq o.row t.row).and (Test.lt o.col t.col)).and (colBetween f o t).not
  | .skipLiteral t, .pick o => same t o
  | _, _ => .constant false

/- Boxes in the order of the two nested occurrence scans. -/
structure Pair (I : Type) where
  v : Cell I
  h : Cell I

def Pair.up (x : Pair I) (r : I → J) : Pair J := ⟨x.v.up r, x.h.up r⟩
def sameBox (x y : Pair I) : Test I := (same x.v y.v).and (same x.h y.h)

def boxes (f : Fields I) : Stream I Pair :=
  fun k => cells f false false fun r v =>
    cells (f.up r) false false fun s h =>
      let g := f.up (s ∘ r)
      guardOut (cross g (v.up s) h) (k (s ∘ r) ⟨v.up s,h⟩)

/-- Each gap gives one column with its source and one row with its target.
For a column, a literal is a pick and a port is an exit (g or h).
For a row, a literal is a marker and a port is an entrance (a or b). -/
inductive End (I : Type) where
  | literal (o : Cell I)
  | bend (o : Cell I)
  | port (horizontal : Bool) (box : Pair I)

/-- One block of the visitor list. In forward order the odd block comes
first. Its traversal is row-major on a horizontal leg, column-major on
a vertical one. The even block uses the other traversal. -/
def block (f : Fields I) (o : Cell I) (horizontal back pos : Bool) : Stream I End :=
  fun k =>
    let byCol := horizontal != pos
    let rev := if horizontal && !pos then !back else back
    cells f byCol rev fun r t =>
      let g := f.up r
      let b : Pair _ := if horizontal then ⟨t,o.up r⟩ else ⟨o.up r,t⟩
      let sign := oddAt g t.col
      let good := (if pos then sign else sign.not).and (cross g b.v b.h)
      guardOut good (k r (.port horizontal b))

def visits (f : Fields I) (o : Cell I) (horizontal back : Bool) : Stream I End :=
  fun k => (block f o horizontal back (!back) k).append (block f o horizontal back back k)

/-- Suppose the passages along a leg are (a₁,b₁),...,(aₖ,bₖ).
The sources of its gaps are start,b₁,...,bₖ.
The targets of the same gaps are a₁,...,aₖ,finish.
This works for an empty leg too. -/
def bothLegs (f : Fields I) (o : Cell I) (back targets : Bool) : Stream I End :=
  fun k =>
    let first := visits f o (!back) back k
    let second := visits f o back back k
    let literal := k id (.literal o)
    let bend := k id (.bend o)
    if targets then join [first,bend,second,literal]
    else join [literal,first,bend,second]

def ends (f : Fields I) (targets : Bool) : Stream I End :=
  fun k => cells f false false fun r o =>
    let g := f.up r
    Code.when (oddAt g o.col)
      (bothLegs g o true targets fun s e => k (s ∘ r) e)
      (bothLegs g o false targets fun s e => k (s ∘ r) e)

/- Cache the all-zero blocks. In particular no pair of midpoints
is adjacent, so the program never scans the gaps inside a gap scan. -/
structure Pads (I : Type) where
  base : I
  boxes : I
  bends : I
  mids : I

def Pads.up (z : Pads I) (r : I → J) : Pads J :=
  ⟨r z.base, r z.boxes, r z.bends, r z.mids⟩

def Pads.all (z : Pads I) : Code I :=
  join [.source z.base,.source z.boxes,.source z.bends,.source z.mids]

def withPads (f : Fields I) (k : ∀ {K : Type}, Fields K → Pads K → Code K) : Code I :=
  let b := base f (fun _ _ => .literal [false])
  let x := boxes f (fun _ _ => .literal (List.replicate 9 false))
  let t := cells f false false (fun _ _ => .literal [false])
  let m := ends f false (fun _ _ => .literal [false])
  .bind b (.bind (x.rename some) (.bind (t.rename (some ∘ some))
    (.bind (m.rename (some ∘ some ∘ some))
      (k (f.up (some ∘ some ∘ some ∘ some)) ⟨some (some (some none)),some (some none),some none,none⟩))))

/-- One bit per gap for a row whose source is a pick, a bend or a box exit. -/
def fromLit (o : Cell I) : End I → Test I
  | .literal t => same o t
  | _ => .constant false

def fromBend (o : Cell I) : End I → Test I
  | .bend t => same o t
  | _ => .constant false

def fromPort (hz : Bool) (b : Pair I) : End I → Test I
  | .port h x => if h == hz then sameBox b x else .constant false
  | _ => .constant false

def baseRow (f : Fields I) (z : Pads I) (x : Node I) : Code I :=
  let bs := base f (fun r y => one (baseEdge (f.up r) (x.up r) y))
  let ms : Code I := match x with
    | .pick o => ends f false (fun r e => one (fromLit (o.up r) e))
    | _ => .source z.mids
  join [bs,.source z.boxes,.source z.bends,ms]

def bendRow (f : Fields I) (z : Pads I) (o : Cell I) : Code I :=
  join [.source z.base,.source z.boxes,.source z.bends,
    ends f false (fun r e => one (fromBend (o.up r) e))]

/-- Box order a,b,m,z,d,g,h,p,q. An empty part of a row is nine zeros. -/
def nine (slots : List Nat) : List Bool :=
  (List.range 9).map (fun i => slots.contains i)

def internal : List (List Nat) :=
  [[2],[2],[3],[4],[5,6],[7],[8],[1],[0]]

def boxRow (f : Fields I) (z : Pads I) (b : Pair I) (part : Nat) (dst : List Nat) : Code I :=
  let xs := boxes f fun r y =>
    Code.when (sameBox (b.up r) y) (.literal (nine dst)) (.literal (nine []))
  let ms : Code I := if part == 5 || part == 6 then
      ends f false fun r e => one (fromPort (part == 5) (b.up r) e)
    else .source z.mids
  join [.source z.base,xs,.source z.bends,ms]

def boxRows (f : Fields I) (z : Pads I) (b : Pair I) : Code I :=
  join (internal.zipIdx.map fun x => boxRow f z b x.2 x.1)

def intoMarker (o : Cell I) : Node I → Test I
  | .marker t => same o t
  | _ => .constant false

/-- Each midpoint has one exit. Only the block of its destination is scanned. -/
def midRow (f : Fields I) (z : Pads I) : End I → Code I
  | .literal o =>
    join [base f (fun r y => one (intoMarker (o.up r) y)),.source z.boxes,.source z.bends,.source z.mids]
  | .bend o =>
    join [.source z.base,.source z.boxes,
      cells f false false (fun r y => one (same (o.up r) y)),.source z.mids]
  | .port h b =>
    let hit := if h then nine [0] else nine [1]
    join [.source z.base,
      boxes f (fun r y => .when (sameBox (b.up r) y) (.literal hit) (.literal (nine []))),
      .source z.bends,.source z.mids]

def adjacency (f : Fields I) (z : Pads I) : Code I :=
  join [base f (fun r x => baseRow (f.up r) (z.up r) x),
    boxes f (fun r b => boxRows (f.up r) (z.up r) b),
    cells f false false (fun r o => bendRow (f.up r) (z.up r) o),
    ends f true (fun r e => midRow (f.up r) (z.up r) e)]

/-- The first role always exists. The marker field is one true bit
followed by all but the first bit of the full zero row. -/
def header (z : Pads I) : Code I :=
  .bind z.all (join [.length none,.literal [false,true],
    .bind (.literal [true]) (.drop (some none) none)])

def matrix (f : Fields I) : Code I :=
  withPads f fun g z => (header z).append (adjacency g z)

/- Read each unary field once. The range test checks that the terminating
zero exists, even when the field contains no ones. -/
def leading (i : I) : Code I :=
  .forRange i (guardOut
    (Test.forall (succN (.length none))
      (Test.input (some (some i)) (.length none))) (.literal [true]))

def after (i n : I) : Code I :=
  .bind (succN (Number.length n)).code (.drop (some i) none)

def reject : Code I := .literal [true,true,false,true,false,false,true,false,false]

def parities (width : I) : Code I :=
  .forRange width (one (Test.eq ((Number.length none).mod (.constant 2)) (.constant 1)))

def payload (width count bits : I) : Code I :=
  let n := Number.length width
  let m := Number.length count
  let test := (Test.eq (.length bits) (m.mul n)).and (Test.eq (n.mod (.constant 4)) zero)
  let run := Code.bind (n.div (.constant 2)).code
    (.bind (parities (some width))
      (matrix ⟨some (some bits),some (some count),some (some width),some none,none⟩))
  .when test run reject

def field2 (width tail : I) : Code I :=
  .bind (leading tail)
    (.when (Test.lt (.length none) (.length (some tail)))
      (.bind (after (some tail) none) (payload (some (some width)) (some none) none))
      reject)

def field1 (i : I) : Code I :=
  .bind (leading i)
    (.when (Test.lt (.length none) (.length (some i)))
      (.bind (after (some i) none) (field2 (some none) none))
      reject)

/-- One fixed term for every binary word, with no matrix parameter. -/
def program : Code Unit := field1 ()

end Lax512824Proofs.GeoStream
