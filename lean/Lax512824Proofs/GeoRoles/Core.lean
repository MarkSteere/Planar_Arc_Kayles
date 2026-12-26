import Init

/-!
The base graph. A row is a clause. Column 4i through 4i+3
mean ¬xᵢ, xᵢ, ¬yᵢ, yᵢ in that order. All subscripts here start at zero.
The incidence matrix is the only data consumed by the construction.
-/

namespace Lax512824Proofs.GeoRoles

structure Matrix where
  rounds : Nat
  count : Nat
  bits : List Bool

/-- A failed header check will select the fixed two-vertex graph. -/
def parse (w : List Bool) : Option Matrix :=
  let width := (w.takeWhile id).length
  let tail := w.drop (width + 1)
  let count := (tail.takeWhile id).length
  let bits := tail.drop (count + 1)
  if width < w.length ∧ count < tail.length ∧
      bits.length = count * width ∧ width % 4 = 0 then
    some ⟨width / 4, count, bits⟩
  else none

structure Occ where
  row : Nat
  col : Nat
  deriving DecidableEq, Repr

/-- Visit the set columns of one row in strictly increasing column order. -/
def Matrix.row (f : Matrix) (j : Nat) : List Occ :=
  let width := 4 * f.rounds
  ((List.range width).filter fun c =>
    f.bits[j * width + c]?.getD false).map (fun c => ⟨j,c⟩)

def Matrix.occurrences (f : Matrix) : List Occ :=
  (List.range f.count).flatMap f.row

/-- Even v indexes x, odd v indexes y. Markers and picks carry the same
occurrence label. Two appearances in different clauses can never coincide. -/
inductive Base where
  | fork (v : Nat)
  | merge (v : Nat)
  | lead (v : Nat) (positive : Bool)
  | spare (v : Nat) (positive : Bool)
  | marker (o : Occ)
  | between (next : Occ)
  | bridge (v : Nat)
  | clause (j : Nat)
  | skipClause (j : Nat)
  | pick (o : Occ)
  | skipLiteral (next : Occ)
  | empty (j : Nat)
  | badStart
  | badEnd
  deriving DecidableEq, Repr

/-- True is a square (E). False is a circle (U). -/
def Base.square : Base → Bool
  | .fork v => v % 2 == 1
  | .spare .. | .marker _ | .bridge _ | .skipClause _ | .pick _ |
    .empty _ | .badEnd => true
  | _ => false

def steps {α : Type} (xs : List α) : List (α × α) :=
  xs.zip xs.tail

/-- Consecutive squares have a circle between them. Each circle carries
the occurrence that follows it, giving it a unique role. -/
def separated (square delay : Occ → Base) (xs : List Occ) : List Base :=
  match xs with
  | [] => []
  | a :: more => square a :: more.flatMap (fun b => [delay b, square b])

def Matrix.variables (f : Matrix) : List Nat := List.range (2 * f.rounds)

def Matrix.branch (f : Matrix) (v : Nat) (positive : Bool) : List Base :=
  let col := 2 * v + positive.toNat
  let hits := f.occurrences.filter (fun o => o.col == col)
  let first := if v % 2 == 1 then [Base.lead v positive] else []
  first ++ (if hits.isEmpty then [.spare v positive]
            else separated .marker .between hits)

/-- The forced square after a y merge is outside both branches. -/
def bridgeList (v : Nat) : List Base :=
  if v % 2 == 1 then [.bridge v] else []

def Matrix.following (f : Matrix) (v : Nat) : Base :=
  if v + 1 < 2 * f.rounds then .fork (v+1) else .clause 0

def Matrix.ringEdges (f : Matrix) (v : Nat) : List (Base × Base) :=
  let side : Bool → List (Base × Base) := fun sign => steps ([Base.fork v] ++ f.branch v sign ++ [.merge v])
  side true ++ side false ++
    steps ([Base.merge v] ++ bridgeList v ++ [f.following v])

/-- With no clauses a single terminal U selector remains, including at zero rounds. -/
def Matrix.selectors (f : Matrix) : List Nat := List.range (max 1 f.count)

def Matrix.choices (f : Matrix) (j : Nat) : List Base :=
  if f.count == 0 then []
  else if (f.row j).isEmpty then [.empty j]
  else separated .pick .skipLiteral (f.row j)

def Matrix.clauseEdges (f : Matrix) (j : Nat) : List (Base × Base) :=
  steps (.clause j :: f.choices j) ++
    (if j+1 < f.count then steps [Base.clause j, .skipClause j, .clause (j+1)] else [])

def Matrix.block (f : Matrix) (j : Nat) : List Base :=
  [.clause j] ++ f.choices j ++ (if j+1 < f.count then [.skipClause j] else [])

/-- Increasing parabola rank. Its first role is the already marked start.
Reversing the whole concatenation reverses both variables and branch interiors. -/
def Matrix.order (f : Matrix) : List Base :=
  let front := f.variables.flatMap fun v =>
    [.fork v] ++ f.branch v true ++ [.merge v] ++ bridgeList v
  let back := f.variables.flatMap fun v => f.branch v false
  front ++ f.selectors.flatMap f.block ++ back.reverse

def Matrix.baseEdges (f : Matrix) : List (Base × Base) :=
  f.variables.flatMap f.ringEdges ++ f.selectors.flatMap f.clauseEdges

end Lax512824Proofs.GeoRoles
