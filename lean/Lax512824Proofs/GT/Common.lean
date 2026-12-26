import Lax512824Proofs.Program
import Lax512824Proofs.GeoRoles.PrintFinal

/-! Interfaces for the closed printer. Fields specify only the data actually read.
The two parts and the continuation law were suggested by Claude. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
variable {I J : Type}

def Fits (F : Fields I) (a : I → List Bool) (f : Matrix) : Prop :=
  a F.bits = f.bits ∧
  (a F.rows).length = f.count ∧
  (a F.width).length = 4 * f.rounds ∧
  (a F.vars).length = 2 * f.rounds ∧
  ∀ c, c < 4 * f.rounds → (a F.parity)[c]?.getD false = (c % 2 == 1)

def MatrixPart : Prop :=
  ∀ (I : Type) (F : Fields I) (a : I → List Bool) (f : Matrix),
    Fits F a f → (matrix F).eval a = Printer.emit f

def HeaderPart : Prop :=
  ∀ w : List Bool,
    match Lax512824Proofs.GeoRoles.parse w with
    | none => program.eval (fun _ => w) = [true,true,false,true,false,false,true,false,false]
    | some f => ∃ (I : Type) (F : Fields I) (a : I → List Bool),
        program.eval (fun _ => w) = (matrix F).eval a ∧ Fits F a f

def Runs {X : Type → Type 1} {Y : Type} (S : Stream I X) (a : I → List Bool)
    (read : ∀ {K : Type}, (K → List Bool) → X K → Y) (xs : List Y) : Prop :=
  ∀ (k : ∀ {J : Type}, (I → J) → X J → Code J) (K : Y → List Bool),
    (∀ {J : Type} (r : I → J) (b : J → List Bool), (∀ i, b (r i) = a i) →
      ∀ x : X J, read b x ∈ xs → (k r x).eval b = K (read b x)) →
    (S k).eval a = xs.flatMap K

def cell (a : I → List Bool) (o : Cell I) : Occ := ⟨o.row.value a, o.col.value a⟩
def pair (a : I → List Bool) (b : Pair I) : Box := ⟨cell a b.v, cell a b.h⟩
def node (a : I → List Bool) : Node I → Base
  | .fork v => .fork (v.value a)
  | .merge v => .merge (v.value a)
  | .lead v p => .lead (v.value a) p
  | .spare v p => .spare (v.value a) p
  | .marker o => .marker (cell a o)
  | .between o => .between (cell a o)
  | .bridge v => .bridge (v.value a)
  | .clause j => .clause (j.value a)
  | .skipClause j => .skipClause (j.value a)
  | .pick o => .pick (cell a o)
  | .skipLiteral o => .skipLiteral (cell a o)
  | .empty j => .empty (j.value a)

def endSite (t : Bool) {I : Type} (a : I → List Bool) : End I → Site
  | .literal o => .base (if t then .marker (cell a o) else .pick (cell a o))
  | .bend o => .bend (cell a o)
  | .port hz b => .box (pair a b)
      (if hz then (if t then .a else .g) else (if t then .b else .h))

def FitsPads (z : Pads I) (a : I → List Bool) (f : Matrix) : Prop :=
  a z.base = List.replicate (Printer.base f).length false ∧
  a z.boxes = List.replicate ((Printer.boxes f).length * 9) false ∧
  a z.bends = List.replicate (Printer.occurrences f false).length false ∧
  a z.mids = List.replicate (Printer.links f).length false

def row (f : Matrix) (x : Role) := (Printer.roles f).map (Printer.edge f x)
def midBits (f : Matrix) (s : Site) := (Printer.roles f).map fun y => y == Role.site s

variable {a : I → List Bool} {b : J → List Bool} {F : Fields I} {f : Matrix}

theorem Fits.up (h : Fits F a f) (r : I → J) (hr : ∀ i, b (r i) = a i) :
    Fits (F.up r) b f := by simpa only [Fits, Fields.up, hr] using h

theorem FitsPads.up {z : Pads I} (h : FitsPads z a f) (r : I → J) (hr : ∀ i, b (r i) = a i) :
    FitsPads (z.up r) b f := by simpa only [FitsPads, Pads.up, hr] using h

theorem rn (x : Number I) (r : I → J) (hr : ∀ i, b (r i) = a i) :
    (x.rename r).value b = x.value a := congrArg x.value (funext hr : b ∘ r = a)

theorem cell_up (o : Cell I) (r : I → J) (hr : ∀ i, b (r i) = a i) :
    cell b (o.up r) = cell a o := by simp only [cell, Cell.up, rn _ _ hr]

theorem pair_up (x : Pair I) (r : I → J) (hr : ∀ i, b (r i) = a i) :
    pair b (x.up r) = pair a x := by simp only [pair, Pair.up, cell_up _ _ hr]

theorem node_up (x : Node I) (r : I → J) (hr : ∀ i, b (r i) = a i) :
    node b (x.up r) = node a x := by
  cases x <;> simp only [node, Node.up, rn _ _ hr, cell_up _ _ hr]

theorem same_ok (a : I → List Bool) (o t : Cell I) :
    (same o t).value a = (cell a o == cell a t) := by
  apply Bool.eq_iff_iff.mpr
  simp [same, Test.and, Test.eq_value, cell]

theorem sameBox_ok (a : I → List Bool) (x y : Pair I) :
    (sameBox x y).value a = (pair a x == pair a y) := by
  apply Bool.eq_iff_iff.mpr
  simp [sameBox, Test.and, same_ok, pair]

theorem join_cons (a : I → List Bool) (x : Code I) (xs : List (Code I)) :
    (join (x :: xs)).eval a = x.eval a ++ (join xs).eval a := rfl
theorem join_nil (a : I → List Bool) : (join []).eval a = [] := rfl
theorem guard_ok (a : I → List Bool) (t : Test I) (p : Code I) :
    (guardOut t p).eval a = if t.value a then p.eval a else [] := by
  rw [guardOut, Code.eval_when]; rfl

end Lax512824Proofs.GeoStream
