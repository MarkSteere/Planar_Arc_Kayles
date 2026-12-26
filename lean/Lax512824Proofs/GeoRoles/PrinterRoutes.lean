import Lax512824Proofs.GeoRoles.PrinterBase

/-!
The six ordering rules suggested by Claude, expressed without numeric
base ranks. All comparisons are of endpoints of listed occurrences.
-/

namespace Lax512824Proofs.GeoRoles.Printer

def positive (o : Occ) : Bool := o.col % 2 == 1

def forward (o : Occ) : Bool := o.col % 2 == 0

def rowFirst (o t : Occ) : Bool :=
  decide (o.row < t.row ∨ (o.row = t.row ∧ o.col < t.col))

def colFirst (o t : Occ) : Bool :=
  decide (o.col < t.col ∨ (o.col = t.col ∧ o.row < t.row))

def markerFirst (o t : Occ) : Bool :=
  if positive o then !positive t || colFirst o t
  else !positive t && colFirst t o

/-- Compare only picks and markers. Positive markers precede the
clause blocks. Negative markers follow those blocks in reverse order. -/
def before : Base → Base → Bool
  | .pick o, .pick t => rowFirst o t
  | .marker o, .pick _ => positive o
  | .pick _, .marker t => !positive t
  | .marker o, .marker t => markerFirst o t
  | _, _ => false

def low (o : Occ) : Base := if positive o then .marker o else .pick o

def high (o : Occ) : Base := if positive o then .pick o else .marker o

def crossing (v h : Occ) : Bool :=
  before (low v) (low h) && before (low h) (high v) && before (high v) (high h)

def boxes (f : Matrix) : List Box :=
  let os := occurrences f false
  os.flatMap fun v => os.flatMap fun h =>
    if crossing v h then [⟨v,h⟩] else []

/-- The key of a horizontal passage is the high end of the other
return. The key of a vertical passage is its low end. A backward
scan reverses both the two blocks and each block's internal order. -/
def visitors (f : Matrix) (o : Occ) (horizontal : Bool) : List Occ :=
  let back := !(forward o)
  let meets := fun t => if horizontal then crossing t o else crossing o t
  let odds := (if horizontal then occurrences f back else byColumn f back).flatMap
    fun t => if positive t && meets t then [t] else []
  let evens := (if horizontal then byColumn f (!back) else occurrences f back).flatMap
    fun t => if !positive t && meets t then [t] else []
  if back then evens ++ odds else odds ++ evens

def port (o : Occ) (horizontal : Bool) (t : Occ) : Passage :=
  if horizontal then (.box ⟨t,o⟩ .a, .box ⟨t,o⟩ .g)
  else (.box ⟨o,t⟩ .b, .box ⟨o,t⟩ .h)

def ahead (o : Occ) (horizontal : Bool) (t u : Occ) : Bool :=
  let key := if horizontal then high else low
  if forward o then before (key t) (key u) else before (key u) (key t)

/-- Print the gaps in travel order. An empty leg has one gap. For
a nonempty leg, emit the first gap and one gap per departing port.
The next visitor has no third visitor strictly between it and this one. -/
def leg (f : Matrix) (o : Occ) (horizontal : Bool) : List (Site × Site) :=
  let first := horizontal == forward o
  let src := if first then Site.base (.pick o) else Site.bend o
  let dst := if first then Site.bend o else Site.base (.marker o)
  let xs := visitors f o horizontal
  let lt := ahead o horizontal
  let ports := port o horizontal
  if xs.any (fun _ => true) then
    let initial := xs.flatMap fun t =>
      if xs.any (fun u => lt u t) then [] else [(src,(ports t).1)]
    let rest := xs.flatMap fun t =>
      let a := (ports t).2
      if xs.any (lt t) then
        xs.flatMap fun u =>
          if lt t u && !(xs.any fun z => lt t z && lt z u)
          then [(a,(ports u).1)] else []
      else [(a,dst)]
    initial ++ rest
  else [(src,dst)]

def links (f : Matrix) : List (Site × Site) :=
  (occurrences f false).flatMap fun o =>
    leg f o (forward o) ++ leg f o (!(forward o))

end Lax512824Proofs.GeoRoles.Printer
