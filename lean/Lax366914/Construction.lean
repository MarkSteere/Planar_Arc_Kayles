import Lax366914.Geography
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
---
title: The Node Kayles graph constructed from a Geography instance
type: definition
---
Each arc becomes an action. Distinct actions conflict if they have the same
tail or the same head. Each incoming and outgoing pair at a vertex receives
a transition path of that vertex's weight, attached to both actions. A
vertex with both kinds of arc also gives one reply path of the other weight,
attached to all its outgoing actions. A weight of 4 means 13 vertices and
a weight of 8 means 68 vertices. An attachment joins every path vertex to
the indicated action.

The charge at an action is the XOR of its incident path weights. Private
paths correct this to zero at an exit from the start and to the tail's
weight elsewhere. If the XOR of all path weights is then nonzero, an extra
vertex is joined to one designated exit from the start. Balancing paths
attached only to this extra vertex cancel that XOR.

The finite index type includes unused slots. The game starts on exactly
the vertices in `live`. The induced graph on that set is the output graph.
-/

namespace Lax366914.Construction

open Geography
open scoped Classical

/-- An ordered pair is an action precisely when it is an arc of the input. -/
abbrev Arc (G : Input) := Fin G.n × Fin G.n

def StartArc (G : Input) (a : Arc G) : Prop :=
  G.arc a.1 a.2 ∧ a.1 = G.start

/-- Tags in order are transition, reply, private and balancing. The two
Booleans in the last two alternatives select the weight, false for 4
and true for 8. A pair of opposite arcs gives two transition tags. -/
abbrev Path (G : Input) :=
  (Arc G × Arc G) ⊕ Fin G.n ⊕ (Arc G × Bool) ⊕ Bool

/-- On the left, `some e` is an action and `none` is the extra vertex.
On the right, a path tag and a zero-based position name a path vertex. -/
abbrev Vertex (G : Input) := Option (Arc G) ⊕ (Path G × Fin 68)

def label (color : Bool) : ℕ := if color then 8 else 4

def weight (G : Input) (c : Fin G.n → Bool) : Path G → ℕ
  | .inl (e, _) => label (c e.2)
  | .inr (.inl v) => label (!(c v))
  | .inr (.inr (.inl (_, b))) => label b
  | .inr (.inr (.inr b)) => label b

def lengthOf (w : ℕ) : ℕ := if w = 4 then 13 else 68

def attached (G : Input) : Path G → Option (Arc G) → Prop
  | .inl (e, f), some x => x = e ∨ x = f
  | .inr (.inl v), some x => x.1 = v
  | .inr (.inr (.inl (e, _))), some x => x = e
  | .inr (.inr (.inr _)), none => True
  | _, _ => False

/-- The path set before the private corrections. -/
def basic (G : Input) : Path G → Prop
  | .inl (e, f) => G.arc e.1 e.2 ∧ G.arc f.1 f.2 ∧ e.2 = f.1
  | .inr (.inl v) => (∃ u, G.arc u v) ∧ ∃ w, G.arc v w
  | _ => False

/-- XOR is parity in each of the two weight classes. Each path is
counted once, regardless of the number of attachments. -/
noncomputable def total (G : Input) (c : Fin G.n → Bool) (S : Finset (Path G)) : ℕ :=
  4 * ((S.filter (fun i => weight G c i = 4)).card % 2) +
  8 * ((S.filter (fun i => weight G c i = 8)).card % 2)

def desired (G : Input) (c : Fin G.n → Bool) (e : Arc G) : ℕ :=
  if e.1 = G.start then 0 else label (c e.1)

noncomputable def correction (G : Input) (c : Fin G.n → Bool) (e : Arc G) : ℕ :=
  total G c (Finset.univ.filter (fun i => basic G i ∧ attached G i (some e))) ^^^
    desired G c e

def hasBit (w : ℕ) (b : Bool) : Prop :=
  w.testBit (if b then 3 else 2) = true

noncomputable def beforeBalance (G : Input) (c : Fin G.n → Bool) : Path G → Prop
  | .inr (.inr (.inl (e, b))) => G.arc e.1 e.2 ∧ hasBit (correction G c e) b
  | i => basic G i

noncomputable def imbalance (G : Input) (c : Fin G.n → Bool) : ℕ :=
  total G c (Finset.univ.filter (beforeBalance G c))

noncomputable def present (G : Input) (c : Fin G.n → Bool) : Path G → Prop
  | .inr (.inr (.inr b)) => hasBit (imbalance G c) b
  | i => beforeBalance G c i

noncomputable def inUse (G : Input) (c : Fin G.n → Bool) : Vertex G → Prop
  | .inl (some e) => G.arc e.1 e.2
  | .inl none => imbalance G c ≠ 0
  | .inr (i, k) => present G c i ∧ k.val < lengthOf (weight G c i)

noncomputable def live (G : Input) (c : Fin G.n → Bool) : Finset (Vertex G) :=
  Finset.univ.filter (inUse G c)

/-- One orientation suffices for each edge. The graph constructor takes
the symmetric closure and excludes self-loops. -/
def link (G : Input) (a : Arc G) : Vertex G → Vertex G → Prop
  | .inl (some e), .inl (some f) => e.1 = f.1 ∨ e.2 = f.2
  | .inl none, .inl (some e) => e = a
  | .inr (i, _), .inl t => attached G i t
  | .inr (i, k), .inr (j, l) => i = j ∧ k.val + 1 = l.val
  | _, _ => False

noncomputable def network (G : Input) (c : Fin G.n → Bool) (a : Arc G) :
    SimpleGraph (Vertex G) :=
  SimpleGraph.fromRel (fun x y => inUse G c x ∧ inUse G c y ∧ link G a x y)

noncomputable def inducedNetwork (G : Input) (c : Fin G.n → Bool) (a : Arc G) :
    SimpleGraph {x : Vertex G // x ∈ live G c} :=
  (network G c a).induce (↑(live G c) : Set (Vertex G))

end Lax366914.Construction
