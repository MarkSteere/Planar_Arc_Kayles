import Lax366914.Construction
import Lax434930Proofs.InclusionAux.TimeHelpers.OutputTests

/-! The reduction is a finite streaming program. Index expressions denote
source vertices. A read context records the input register and vertex count.
Correctness will only be needed on the promised valid encodings. -/

namespace Lax366914Proofs.NKPoly
open Lax366914 Geography Construction
open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming Lax434930.PolynomialTime
open scoped Classical

variable {I J : Type} {a : I → Word} {b : J → Word} {G : Input}

structure Read (I : Type) where
  i : I
  n : Number I

structure Good (R : Read I) (a : I → Word) (G : Input) : Prop where
  word : a R.i = Geography.word G
  size : R.n.value a = G.n
  valid : Valid G

variable {R : Read I}

def Read.lift (R : Read I) (r : I → J) : Read J := ⟨r R.i, R.n.rename r⟩

theorem Good.lift (h : Good R a G) (r : I → J) (hb : ∀ i, b (r i) = a i) :
    Good (R.lift r) b G :=
  ⟨(hb _).trans h.word, (congrArg R.n.value (show b ∘ r = a from funext hb)).trans h.size,
   h.valid⟩

abbrev EA (I : Type) := Number I × Number I
abbrev EP (I : Type) := (EA I × EA I) ⊕ Number I ⊕ (EA I × Bool) ⊕ Bool
abbrev EV (I : Type) := Option (EA I) ⊕ (EP I × Fin 68)

def repA (a : I → Word) (G : Input) (x : EA I) (v : Arc G) : Prop :=
  x.1.value a = v.1.val ∧ x.2.value a = v.2.val

def repP (a : I → Word) (G : Input) : EP I → Path G → Prop
  | .inl (x,y), .inl (e,f) => repA a G x e ∧ repA a G y f
  | .inr (.inl x), .inr (.inl v) => x.value a = v.val
  | .inr (.inr (.inl (x,t))), .inr (.inr (.inl (e,u))) => repA a G x e ∧ t = u
  | .inr (.inr (.inr t)), .inr (.inr (.inr u)) => t = u
  | _, _ => False

def repO (a : I → Word) (G : Input) : Option (EA I) → Option (Arc G) → Prop
  | some x, some e => repA a G x e
  | none, none => True
  | _, _ => False

def repV (a : I → Word) (G : Input) : EV I → Vertex G → Prop
  | .inl t, .inl u => repO a G t u
  | .inr (x,k), .inr (y,l) => repP a G x y ∧ k = l
  | _, _ => False

theorem andT (x y : Test I) (a : I → Word) :
    (x.and y).value a = true ↔ x.value a = true ∧ y.value a = true := by
  simp only [Test.and, Bool.and_eq_true]

theorem orT (x y : Test I) (a : I → Word) :
    (x.or y).value a = true ↔ x.value a = true ∨ y.value a = true := by
  simp only [Test.or, Bool.or_eq_true]

theorem notT (x : Test I) (a : I → Word) :
    x.not.value a = true ↔ ¬ x.value a = true := by simp [Test.not]

theorem eqT (x y : Number I) (a : I → Word) :
    (Test.eq x y).value a = true ↔ x.value a = y.value a := by
  rw [Test.eq_value, decide_eq_true_eq]

theorem ltT (x y : Number I) (a : I → Word) :
    (Test.lt x y).value a = true ↔ x.value a < y.value a := by
  simp [Test.lt]

def eqA (x y : EA I) : Test I := (Test.eq x.1 y.1).and (Test.eq x.2 y.2)

theorem eqA_ok {x y : EA I} {e f : Arc G} (hx : repA a G x e) (hy : repA a G y f) :
    (eqA x y).value a = true ↔ e = f := by
  rw [eqA, andT, eqT, eqT, hx.1, hx.2, hy.1, hy.2, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]

def eqP : EP I → EP I → Test I
  | .inl (e,f), .inl (g,h) => (eqA e g).and (eqA f h)
  | .inr (.inl v), .inr (.inl w) => Test.eq v w
  | .inr (.inr (.inl (e,t))), .inr (.inr (.inl (f,s))) =>
      (eqA e f).and (.constant (decide (t = s)))
  | .inr (.inr (.inr t)), .inr (.inr (.inr s)) => .constant (decide (t = s))
  | _, _ => .constant false

theorem eqP_ok {p q : EP I} {x y : Path G} (hp : repP a G p x) (hq : repP a G q y) :
    (eqP p q).value a = true ↔ x = y := by
  rcases p with ⟨e,f⟩|v|⟨e,t⟩|t <;> rcases x with ⟨i,j⟩|u|⟨i,s⟩|s <;>
    simp only [repP] at hp <;> try contradiction
  all_goals
    rcases q with ⟨g,k⟩|w|⟨g,d⟩|d <;> rcases y with ⟨l,m⟩|z|⟨l,r⟩|r <;>
      simp only [repP] at hq <;> try contradiction
  all_goals simp [eqP, Test.constant, andT, eqT]
  · rw [eqA_ok hp.1 hq.1, eqA_ok hp.2 hq.2]
  · rw [hp,hq,Fin.ext_iff]
  · rw [eqA_ok hp.1 hq.1,hp.2,hq.2]
  · rw [hp,hq]

def eqO : Option (EA I) → Option (EA I) → Test I
  | some x,some y => eqA x y
  | none,none => .constant true
  | _,_ => .constant false

theorem eqO_ok {p q : Option (EA I)} {x y : Option (Arc G)} (hp : repO a G p x)
    (hq : repO a G q y) : (eqO p q).value a = true ↔ x = y := by
  cases p <;> cases x <;> simp only [repO] at hp <;> try contradiction
  all_goals cases q <;> cases y <;> simp only [repO] at hq <;> try contradiction
  all_goals simp [eqO, Test.constant]
  exact eqA_ok hp hq

def eqV : EV I → EV I → Test I
  | .inl t, .inl u => eqO t u
  | .inr (p,k), .inr (q,l) => (eqP p q).and (.constant (decide (k = l)))
  | _,_ => .constant false

theorem eqV_ok {p q : EV I} {x y : Vertex G} (hp : repV a G p x) (hq : repV a G q y) :
    (eqV p q).value a = true ↔ x = y := by
  rcases p with e|⟨p,k⟩ <;> rcases x with f|⟨x,l⟩ <;>
    simp only [repV] at hp <;> try contradiction
  all_goals
    rcases q with g|⟨q,r⟩ <;> rcases y with m|⟨y,s⟩ <;>
      simp only [repV] at hq <;> try contradiction
  all_goals simp [eqV, Test.constant, andT]
  · exact eqO_ok hp hq
  · rw [eqP_ok hp.1 hq.1,hp.2,hq.2]

end Lax366914Proofs.NKPoly
