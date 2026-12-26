import PAK.Construction
import PAK.Tree

/-!
# Regular positions for Planar Bipartite Arc Kayles v2.1.1

Every declaration below describes a set, a condition or an
obligation. Subsequent modules prove individual obligations.

Input for the simulator is a core S, with all detached pieces removed.
The ordinary graph is induced on S. In particular a surviving post and
a surviving mark retain their prescribed spoke automatically.

Test cases for the simulator at an ordinary site with entrance alone:
* Removing one of the two copies of each shared index is permitted.
* One missing copy and one remnant of that same index is forbidden.
* Two different indices may have remnants at the same time.
* A private exit copy with index 3 may never stand in for a shared copy.
* A detached component belongs in Board.After, outside the regular core.
-/
namespace PAK.Core

open Lax366914 PAK.Construction PAK.Data
open Lax783278.ArcKayles Lax783278.Grundy
open scoped Classical

variable {n : ℕ}

/-- The exact set of original vertex numbers represented in a physical
copy, with neither renumbering nor merging of isomorphic copies. -/
def slice (S : Finset (Vertex n)) (i : Fin n) (k : Fin 38) : Finset ℕ :=
  (Finset.univ.filter fun v : Fin 43 => limb i k v ∈ S).image Fin.val

def intact (c : Fin n → Bool) (S : Finset (Vertex n)) (i : Fin n) (k : Fin 38) : Prop :=
  slice S i k = Tree.full (copy (lab c i) k)

/-- Private entrance and shared copies have numbers 0 through 31.
Private exit copies never use up any entrance allowance, even if their
indices coincide with those of entrance copies. -/
def exception (c : Fin n → Bool) (S : Finset (Vertex n)) (i : Fin n) (k : Fin 38) : Prop :=
  k.val < 32 ∧ ¬ intact c S i k

/-- Tree.Remnant is the least closed family on page 4, computed separately
for each label and index. An empty slice also consumes the allowance. -/
def entranceOnly (c : Fin n → Bool) (S : Finset (Vertex n)) (i : Fin n) : Prop :=
  (∀ k : Fin 38, 32 ≤ k.val → slice S i k = ∅) ∧
  (∀ k, exception c S i k →
    slice S i k = ∅ ∨ Tree.Remnant (lab c i) (index (lab c i) k) (slice S i k)) ∧
  (∀ k l, exception c S i k → exception c S i l →
    index (lab c i) k = index (lab c i) l → k = l)

/-- The four post patterns from page 5. The lower bound 24 keeps exactly
the eight shared and six private exit copies at an exit-only site. -/
def site (c : Fin n → Bool) (S : Finset (Vertex n)) (i : Fin n) : Prop :=
  if A i ∈ S then
    if B i ∈ S then ∀ k, intact c S i k
    else entranceOnly c S i
  else if B i ∈ S then
    ∀ k : Fin 38, if 24 ≤ k.val then intact c S i k else slice S i k = ∅
  else ∀ k, slice S i k = ∅

variable (D : Geography.Input) (c : Fin D.n → Bool) (hc : Geography.Bipartition D c)

/-- Containment in live excludes the start entrance, the start's private
entrance copies, and every unused vertex slot. We impose no reachability
condition and no numerical game-value hypothesis on a regular core. -/
def regular (S : Finset (Vertex D.n)) : Prop :=
  S ⊆ live D c ∧
  Posts.Unique ((layout D c hc).A S) ((layout D c hc).B S) ∧
  ∀ i, site c S i

local notation "L" => layout D c hc
local notation "R" => regular D c hc

/-! The source bound, the thirteen position rules and initial regularity.
The names and order below agree with PAK.Board.Rules. -/
namespace Goal

def degree : Prop := ∀ i, Geography.outdegree D i ≤ 2

def unique : Prop := ∀ {S}, R S → Posts.Unique ((L).A S) ((L).B S)

def small : Prop := ∀ {S}, R S → (L).forest S < 16

def balanced : Prop := ∀ {S}, R S → (L).A S ⊆ (L).B S → (L).forest S = 0

def classify : Prop := ∀ {S e}, R S → e ∈ moves (L).graph S → (L).Shape S e

def follow : Prop := ∀ {S e}, R S → e ∈ Posts.choices D ((L).A S) ((L).B S) →
    (L).After R (remove S ((L).b e.1) ((L).a e.2))

def low : Prop := ∀ {S e}, R S → e ∈ moves (L).graph ((L).P S) →
    (L).forest S ^^^ value (L).graph (remove ((L).P S) e.1 e.2) < 4 →
    (L).After R (remove S e.1 e.2)

def supply : Prop := ∀ {S i}, R S → i ∈ (L).A S → i ∉ (L).B S →
    ∀ q : ℕ, q < 16 → q / 4 ≠ (L).label i / 4 →
    ∃ x ∈ (L).P S, (L).graph.Adj ((L).a i) x ∧ (L).forest S ^^^ value (L).graph (((L).P S).erase x) = q

def intoA : Prop := ∀ {S i j}, R S → i ∈ (L).B S → j ∈ (L).A S → j ∉ (L).B S → D.arc i j →
    (L).After R (remove S ((L).b i) ((L).a j))

def exit : Prop := ∀ {S i x}, R S → i ∈ (L).B S → x ∈ (L).P S → (L).graph.Adj ((L).b i) x →
    (L).After R (remove S ((L).b i) x) ∧
    let d := (L).forest S ^^^ value (L).graph (((L).P S).erase x)
    d = 3 ∨ Exits.U ((L).label i) d

def entry : Prop := ∀ {S i x}, R S → i ∈ (L).A S → i ∉ (L).B S → x ∈ (L).P S → (L).graph.Adj ((L).a i) x →
    (L).After R (remove S ((L).a i) x) ∧
    (L).forest S ^^^ value (L).graph (((L).P S).erase x) ≠ (L).label i

def early : Prop := ∀ {S i j}, R S → i ∈ (L).B S → i ∈ (L).A S → j ∈ (L).A S → j ∈ (L).B S → D.arc i j →
    (L).Reply R S (remove S ((L).b i) ((L).a j))

def both : Prop := ∀ {S i x}, R S → i ∈ (L).A S → i ∈ (L).B S → x ∈ (L).P S → (L).graph.Adj ((L).a i) x →
    (L).Reply R S (remove S ((L).a i) x)

def internalHigh : Prop := ∀ {S e}, R S → e ∈ moves (L).graph ((L).P S) →
    4 ≤ (L).forest S ^^^ value (L).graph (remove ((L).P S) e.1 e.2) →
    (L).Reply R S (remove S e.1 e.2)

def initial : Prop := R (live D c)

end Goal

/-- Full target using the exact structure required by Construction.sameWinner.
The only source constraints used in the local analysis are the supplied
bipartition and the outdegree bound. -/
def obligations : Prop := (L).Rules R ∧ Goal.initial D c hc

def target : Prop :=
  ∀ (G : Geography.Input) (color : Fin G.n → Bool) (bip : Geography.Bipartition G color),
    Goal.degree G → obligations G color bip

end PAK.Core
