import Lax366914.Construction
import Lax434930Proofs.InclusionAux.TimeHelpers.OutputNumbers
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-! Finite domains for the polynomial-time construction.
A domain describes an ordered enumeration and its implementation by bounded loops.
The correctness condition accounts for fresh counters introduced by nested loops. -/

namespace Lax366914Proofs.NKPoly

open Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
open Lax434930.PolynomialTime Lax366914.Geography

universe u v

structure Domain.{w} where
  T : Input → Type
  S : Type → Type w
  ok : {I : Type} → (I → Word) → (G : Input) → S I → T G → Prop
  ren : {I J : Type} → (I → J) → S I → S J
  ren_ok : ∀ {I J : Type} (r : I → J) (a : I → Word) (b : J → Word) (G : Input) (s : S I)
    (v : T G), (∀ i, b (r i) = a i) → ok a G s v → ok b G (ren r s) v
  vals : (G : Input) → List (T G)
  nodup : ∀ G, (vals G).Nodup
  mem : ∀ G (v : T G), v ∈ vals G
  loop : {I : Type} → Number I → (∀ {J : Type}, (I → J) → S J → Code J) → Code I
  run : ∀ {I : Type} (n : Number I) (body : ∀ {J : Type}, (I → J) → S J → Code J)
    (a : I → Word) (G : Input) (f : T G → Word), n.value a = G.n →
    (∀ {J : Type} (r : I → J) (b : J → Word), (∀ i, b (r i) = a i) →
      ∀ s v, ok b G s v → (body r s).eval b = f v) →
    (loop n body).eval a = (vals G).flatMap f

def points : Domain.{1} where
  T G := Fin G.n
  S I := Number I
  ok a _ s v := s.value a = v.val
  ren r s := s.rename r
  ren_ok r a b _ s _ hr h := by
    change s.value (b ∘ r) = _
    rw [show b ∘ r = a from funext hr]
    exact h
  vals G := List.finRange G.n
  nodup _ := List.nodup_finRange _
  mem _ _ := List.mem_finRange _
  loop n body := Code.loop n (body some (.length none))
  run n body a G f hn hb := by
    rw [Code.eval_loop, hn]
    have hv : (List.finRange G.n).map Fin.val = List.range G.n := by
      apply List.ext_getElem <;> simp
    rw [← hv, List.flatMap_map]
    apply List.flatMap_congr
    intro v _
    exact hb some (extend a (List.replicate v.val true)) (fun _ => rfl)
      (.length none) v (List.length_replicate ..)

private def emitList {I A : Type} (body : A → Code I) (xs : List A) : Code I :=
  xs.foldr (fun x rest => .append (body x) rest) (.literal [])

private theorem emitList_eval {I A : Type} (body : A → Code I) (xs : List A) (a : I → Word)
    (f : A → Word) (hb : ∀ v, (body v).eval a = f v) :
    (emitList body xs).eval a = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (body x).eval a ++ (emitList body xs).eval a = f x ++ xs.flatMap f
    rw [hb, ih]

noncomputable def finite (A : Type) [Fintype A] : Domain.{0} where
  T _ := A
  S _ := A
  ok _ _ s v := s = v
  ren _ s := s
  ren_ok _ _ _ _ _ _ _ h := h
  vals _ := (Finset.univ : Finset A).toList
  nodup _ := Finset.nodup_toList _
  mem _ _ := by simp
  loop _ body := emitList (body id) (Finset.univ : Finset A).toList
  run _ body a _ f _ hb := emitList_eval (body id) _ a f (fun v =>
    hb id a (fun _ => rfl) v v rfl)

def Domain.sum (D : Domain.{u}) (E : Domain.{v}) : Domain.{max u v} where
  T G := D.T G ⊕ E.T G
  S I := D.S I ⊕ E.S I
  ok a G s v := match s, v with
    | .inl x, .inl y => D.ok a G x y
    | .inr x, .inr y => E.ok a G x y
    | _, _ => False
  ren r s := s.map (D.ren r) (E.ren r)
  ren_ok r a b G s v hr h := by
    cases s <;> cases v
    · exact D.ren_ok r a b G _ _ hr h
    · exact False.elim h
    · exact False.elim h
    · exact E.ren_ok r a b G _ _ hr h
  vals G := (D.vals G).map Sum.inl ++ (E.vals G).map Sum.inr
  nodup G := by
    refine ((D.nodup G).map Sum.inl_injective).append
      ((E.nodup G).map Sum.inr_injective) ?_
    intro z hz hz'
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    obtain ⟨y, _, he⟩ := List.mem_map.mp hz'
    cases he
  mem G v := by
    cases v with
    | inl x => exact List.mem_append.mpr (.inl (List.mem_map_of_mem (D.mem G x)))
    | inr y => exact List.mem_append.mpr (.inr (List.mem_map_of_mem (E.mem G y)))
  loop n body := .append (D.loop n (fun r s => body r (.inl s)))
    (E.loop n (fun r s => body r (.inr s)))
  run n body a G f hn hb := by
    rw [Code.eval, List.flatMap_append, List.flatMap_map, List.flatMap_map]
    exact congrArg₂ List.append
      (D.run n (fun r s => body r (.inl s)) a G (f ∘ Sum.inl) hn
        (fun r b hr s v h => hb r b hr (.inl s) (.inl v) h))
      (E.run n (fun r s => body r (.inr s)) a G (f ∘ Sum.inr) hn
        (fun r b hr s v h => hb r b hr (.inr s) (.inr v) h))

def Domain.prod (D : Domain.{u}) (E : Domain.{v}) : Domain.{max u v} where
  T G := D.T G × E.T G
  S I := D.S I × E.S I
  ok a G s v := D.ok a G s.1 v.1 ∧ E.ok a G s.2 v.2
  ren r s := (D.ren r s.1, E.ren r s.2)
  ren_ok r a b G s v hr h :=
    ⟨D.ren_ok r a b G s.1 v.1 hr h.1, E.ren_ok r a b G s.2 v.2 hr h.2⟩
  vals G := (D.vals G) ×ˢ (E.vals G)
  nodup G := (D.nodup G).product (E.nodup G)
  mem G v := List.mem_product.mpr ⟨D.mem G v.1,E.mem G v.2⟩
  loop n body := D.loop n (fun r s =>
    E.loop (n.rename r) (fun t u => body (t ∘ r) (D.ren t s, u)))
  run n body a G f hn hb := by
    have hp : ((D.vals G) ×ˢ (E.vals G)).flatMap f =
        (D.vals G).flatMap (fun v => (E.vals G).flatMap (fun w => f (v,w))) := by
      simp only [SProd.sprod, List.product, List.flatMap_assoc, List.flatMap_map]
    rw [hp]
    refine D.run n _ a G _ hn ?_
    intro J r b hr s v hs
    have hn' : (n.rename r).value b = G.n := by
      change n.value (b ∘ r) = _
      rw [show b ∘ r = a from funext hr, hn]
    refine E.run (n.rename r) _ b G _ hn' ?_
    intro K t c ht u w hu
    apply hb (t ∘ r) c (fun i => (ht (r i)).trans (hr i)) (D.ren t s, u) (v,w)
    exact ⟨D.ren_ok t b c G s v ht hs, hu⟩

def Domain.opt (D : Domain.{u}) : Domain.{u} where
  T G := Option (D.T G)
  S I := Option (D.S I)
  ok a G s v := match s, v with
    | some x, some y => D.ok a G x y
    | none, none => True
    | _, _ => False
  ren r s := s.map (D.ren r)
  ren_ok r a b G s v hr h := by
    cases s <;> cases v
    · exact True.intro
    · exact False.elim h
    · exact False.elim h
    · exact D.ren_ok r a b G _ _ hr h
  vals G := none :: (D.vals G).map some
  nodup G := List.nodup_cons.mpr
    ⟨by simp, (D.nodup G).map (Option.some_injective _)⟩
  mem G v := by
    cases v with
    | none => exact List.mem_cons_self
    | some x => exact List.mem_cons.mpr (.inr (List.mem_map_of_mem (D.mem G x)))
  loop n body := .append (body id none) (D.loop n (fun r s => body r (some s)))
  run n body a G f hn hb := by
    rw [Code.eval, List.flatMap_cons, List.flatMap_map]
    exact congrArg₂ List.append (hb id a (fun _ => rfl) none none True.intro)
      (D.run n (fun r s => body r (some s)) a G (f ∘ some) hn
        (fun r b hr s v h => hb r b hr (some s) (some v) h))

end Lax366914Proofs.NKPoly
