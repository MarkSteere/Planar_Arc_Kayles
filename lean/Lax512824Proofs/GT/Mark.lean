import Lax512824Proofs.GT.RowLists

/-! The header of the emitted graph. Its one marked role comes first, and the
no-repetition fact ensures that every other mark is false. -/
namespace Lax512824Proofs.GeoStream
open Lax512824Proofs.GeoRoles Lax434930Proofs.InclusionAux.TimeHelpers.Streaming
variable {I : Type} {z : Pads I} {a : I → List Bool} {f : Matrix}

theorem all_zeros (hz : FitsPads z a f) :
    z.all.eval a = (Printer.roles f).map (fun _ => false) := by
  rw [roles_map, zero_boxes]
  simp only [Pads.all, join_cons, join_nil, Code.eval, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2,
    List.append_nil, List.append_assoc, List.map_const']

private theorem mark_once (xs : List Role) (s : Role) (hs : xs.head? = some s) (hn : xs.Nodup) :
    xs.map (fun x => x == s) = true :: (xs.map (fun _ => false)).drop 1 := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have he : x = s := Option.some.inj hs
    subst x
    have no := (List.nodup_cons.mp hn).1
    simp only [List.map_cons, beq_self_eq_true, List.drop_succ_cons, List.drop_zero,
      List.cons.injEq, true_and]
    apply List.map_congr_left
    intro t ht
    exact beq_eq_false_iff_ne.mpr (fun e => no (e ▸ ht))

def prefixBits (f : Matrix) : List Bool :=
  let vs := Printer.roles f
  vs.map (fun _ => true) ++ [false] ++ vs.map (fun x => x == Printer.start f)

theorem header_ok (hz : FitsPads z a f) : (header z).eval a = prefixBits f := by
  have hs : (Printer.roles f).head? = some (Printer.start f) := by
    rw [PrinterProof.roles_eq, PrinterProof.start_eq]
  have hn : (Printer.roles f).Nodup := by rw [PrinterProof.roles_eq]; exact f.roles_nodup
  unfold prefixBits
  dsimp only
  rw [mark_once _ _ hs hn, header, Code.eval, all_zeros hz]
  simp only [join_cons, join_nil, Code.eval, extend, Option.elim_some, Option.elim_none,
    List.length_map, List.length_cons, List.length_nil, List.append_nil, List.append_assoc,
    List.cons_append, List.nil_append]
  rw [show (Printer.roles f).map (fun _ => true) =
    List.replicate (Printer.roles f).length true from List.map_const]

end Lax512824Proofs.GeoStream
