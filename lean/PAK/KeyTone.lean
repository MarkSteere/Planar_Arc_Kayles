import PAK.Key

/-! The source color extends to the prepared graph via the descriptors.
The two fresh colors depend on whether we split arcs or extend a sink. -/
namespace PAK.Keys
open Lax366914.Geography PAK.LocalPlan
open scoped Classical

variable {D G : Input}

theorem tone_step (c : Fin D.n → Bool) (hc : Bipartition D c)
    {x y : Key D.n} (h : step D x y) : tone D c x ≠ tone D c y := by
  rcases h with ⟨hx,hy,a,_⟩|⟨hx,hy,a|⟨ns,e⟩⟩|⟨hx,hy,e⟩|⟨hx,e,⟨s,hy⟩|⟨ns,hy⟩⟩
  · simpa [tone,hx,hy] using hc _ _ a
  · have s : splitting D := ⟨y.1,x.1,a⟩
    simpa [tone,hx,hy,s] using hc _ _ a.1
  · simp [tone,hx,hy,ns,e]
  · by_cases s : splitting D <;> simp [tone,hx,hy,s,e]
  · simp [tone,hx,hy,s,e]
  · simp [tone,hx,hy,ns,e]

/-- Transport the descriptor colors to the actual prepared graph. -/
theorem exists_tone (l : Layout D G) (c : Fin D.n → Bool) (hc : Bipartition D c) :
    ∃ b, Bipartition G b ∧ ∀ x, present D x → b (l.atKey x) = tone D c x := by
  choose f hf eq using l.onto
  refine ⟨fun j => tone D c (f j),?_,?_⟩
  · intro i j e
    apply tone_step c hc
    exact (l.edges _ _ (hf i) (hf j)).mpr (by rwa [eq,eq])
  · intro x hx
    exact congrArg (tone D c) (l.inj _ x (hf _) hx (eq _))

end PAK.Keys
