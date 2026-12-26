import PAK.LocalPlan

/-! The remaining machine obligation and an explicit conditional composition.
No external complexity theorem is declared as a project premise. -/
namespace PAK.Reduction
open Lax434930.PolynomialTime
open Lax434930.PolynomialSpace (PSPACE)
open Lax366914.Geography
open Lax783278.Encoding (Graph graphWord arcKayles)
open PAK.Target

/-- Produce the local construction on a valid one-exit source.
There is no requirement to solve the game or test planarity. -/
def Printer : Prop :=
  ∃ f : Word → Word, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
    ∀ D : Input, Valid D → outdegree D D.start = 1 → LocalPlan.Prints D (f (word D))

theorem of_printer (machine : Printer) : reductionStatement := by
  obtain ⟨f,time,emit⟩ := machine
  refine ⟨f,time,fun D h one => ?_⟩
  obtain ⟨H,eq,ex,_,w⟩ := LocalPlan.prints_correct h (emit D h one)
  exact ⟨H,eq,ex,w⟩

/-- The type of the one-exit source hardness result, unfolded. -/
def SourceHard : Prop :=
  ∀ A : Language, A ∈ PSPACE →
    ∃ f : Word → Word, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
      ∀ w, ∃ G : Input, word G = f w ∧ (Valid G ∧ outdegree G G.start = 1) ∧
        (w ∈ A ↔ Winning G)

def Composition : Prop :=
  ∀ f g : Word → Word, Nonempty (Turing.TM2ComputableInPolyTime id id f) →
    Nonempty (Turing.TM2ComputableInPolyTime id id g) →
    Nonempty (Turing.TM2ComputableInPolyTime id id (g ∘ f))

/-- The same printer suffices for both classes, on yes and no inputs.
This is conditional on the explicitly listed mathematical dependencies. -/
theorem promise_of_reduction (source : SourceHard) (mem : arcKayles ∈ PSPACE)
    (comp : Composition) (red : reductionStatement) : promiseStatement := by
  obtain ⟨g,hg,hred⟩ := red
  have hard (C : Graph → Prop) (inc : ∀ H, Exact H → C H) : HardOn C := by
    intro A hA
    obtain ⟨f,hf,hfw⟩ := source A hA
    refine ⟨g ∘ f,comp f g hf hg,fun w => ?_⟩
    obtain ⟨D,hw,⟨hv,one⟩,yes⟩ := hfw w
    obtain ⟨H,hH,hex,win⟩ := hred D hv one
    have e : graphWord H = (g ∘ f) w := hH.trans (congrArg g hw)
    refine ⟨⟨H,e,inc H hex⟩,fun a => ⟨H,e,inc H hex,win.mp (yes.mp a)⟩,?_⟩
    rintro ⟨J,ej,_,wj⟩
    have eq : J = H := Encoding.graph_injective (ej.trans e.symm)
    exact yes.mpr (win.mpr (eq ▸ wj))
  exact ⟨mem,hard Bounded (fun _ h => h.1),hard Exact (fun _ h => h)⟩

theorem promise_of_printer (source : SourceHard) (mem : arcKayles ∈ PSPACE)
    (comp : Composition) (machine : Printer) : promiseStatement :=
  promise_of_reduction source mem comp (of_printer machine)

end PAK.Reduction
