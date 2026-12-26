import Lax512824Proofs.GT.Common

/-! Local composition laws for the base traversal. Each continuation is
required to print correctly only on elements of the list that it visits. -/
namespace Lax512824Proofs.GeoStream.BaseLists
open Lax512824Proofs.GeoRoles Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
variable {I : Type} {a : I → List Bool} {S T : Stream I Node} {xs ys : List Base}

theorem single (x : Node I) :
    Runs (fun k => k id x) a node [node a x] := by
  intro k K hk
  simpa only [List.flatMap_singleton] using hk id a (fun _ => rfl) x List.mem_cons_self

theorem append (hs : Runs S a node xs) (ht : Runs T a node ys) :
    Runs (fun k => (S @k).append (T @k)) a node (xs ++ ys) := by
  intro k K hk
  rw [List.flatMap_append]
  exact congrArg₂ List.append
    (hs k K fun r b h x hx => hk r b h x (List.mem_append_left _ hx))
    (ht k K fun r b h x hx => hk r b h x (List.mem_append_right _ hx))

theorem append3 {U : Stream I Node} {zs : List Base} (hs : Runs S a node xs)
    (ht : Runs T a node ys) (hu : Runs U a node zs) :
    Runs (fun k => join [S @k,T @k,U @k]) a node (xs ++ ys ++ zs) := by
  intro k K hk
  simp only [join_cons, join_nil, List.append_nil]
  rw [List.append_assoc] at hk ⊢
  exact append hs (append ht hu) k K hk

theorem append4 {U V : Stream I Node} {zs ws : List Base} (hs : Runs S a node xs)
    (ht : Runs T a node ys) (hu : Runs U a node zs) (hv : Runs V a node ws) :
    Runs (fun k => join [S @k,T @k,U @k,V @k]) a node (xs ++ ys ++ zs ++ ws) := by
  rw [List.append_assoc xs ys zs]
  rw [List.append_assoc]
  exact append hs (append3 ht hu hv)

theorem select {t : Test I} {p : Bool} (he : t.value a = p)
    (hs : Runs S a node xs) (ht : Runs T a node ys) :
    Runs (fun k => Code.when t (S @k) (T @k)) a node (if p then xs else ys) := by
  intro k K hk
  rw [Code.eval_when, he]
  cases p
  · exact ht k K hk
  · exact hs k K hk

theorem guard {t : Test I} {p : Bool} (he : t.value a = p) (hs : Runs S a node xs) :
    Runs (fun k => guardOut t (S @k)) a node (if p then xs else []) := by
  exact select (T := fun _ => blank) he hs (by intro k K hk; rfl)

theorem eitherOrder (back : Bool) (hs : Runs S a node xs) (ht : Runs T a node ys) :
    Runs (fun k => if back then (T @k).append (S @k) else (S @k).append (T @k))
      a node (if back then ys ++ xs else xs ++ ys) := by
  cases back
  · exact append hs ht
  · exact append ht hs

theorem flatten {s : Stream I Cell} {os : List Occ}
    (hs : Runs s a cell os)
    (body : ∀ {J : Type}, (I → J) → Cell J → Stream J Node)
    {g : Occ → List Base}
    (hb : ∀ {J : Type} (r : I → J) (b : J → List Bool), (∀ i, b (r i) = a i) →
        ∀ o, cell b o ∈ os → Runs (body r o) b node (g (cell b o))) :
    Runs (fun k => s (fun r o => body r o fun u x => k (u ∘ r) x))
      a node (os.flatMap g) := by
  intro k K hk
  rw [List.flatMap_assoc]
  apply hs
  intro J r b hr o ho
  apply hb r b hr o ho (fun u x => k (u ∘ r) x)
  intro A u c hu x hx
  exact hk (u ∘ r) c (fun i => (hu _).trans (hr i)) x
    (List.mem_flatMap.mpr ⟨_,ho,hx⟩)

end Lax512824Proofs.GeoStream.BaseLists
