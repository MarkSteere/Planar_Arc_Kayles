import PAK.CoreDrop

/-! Page 3. Each core edge has an eligible head, and its removal
eliminates at least four distinct posts from the core. -/
namespace PAK.External
open Lax366914.Geography PAK.Subdivision
open scoped Classical

def Eligible (D : Input) (es : List (Edge D.n)) :=
  es.Nodup ∧ ∀ e ∈ es, D.arc e.1 e.2 ∧ indegree D e.2 = 2

variable (D : Input) (hd : Degrees D)
include hd

private theorem finish (m : ℕ) (es : List (Edge D.n)) (he : Eligible D es)
    (budget : 4 * es.length + (active D es).card ≤ D.n)
    (cap : (active D es).card ≤ m) :
    ∃ fs, Eligible D fs ∧ 4 * fs.length ≤ D.n ∧ Ranked (graph (cut D fs)) := by
  induction m generalizing es with
  | zero =>
    exact ⟨es,he,by omega,ranked_of_empty _ (Finset.card_eq_zero.mp (by omega : (active D es).card = 0))⟩
  | succ m ih =>
    rcases (active D es).eq_empty_or_nonempty with empty|hn
    · exact ⟨es,he,by omega,ranked_of_empty _ empty⟩
    obtain ⟨e,ne,a,d,loss⟩ := choose_edge hd hn
    refine ih (e::es) ⟨List.nodup_cons.mpr ⟨ne,he.1⟩,?_⟩ ?_ (by omega)
    · intro f hf
      rcases List.mem_cons.mp hf with rfl|mem
      · exact ⟨a,d⟩
      · exact he.2 f mem
    · rw [List.length_cons]
      omega

/-- The selection uses only the degree hypotheses. -/
theorem select :
    ∃ es, Eligible D es ∧ 4 * es.length ≤ D.n ∧ Ranked (graph (cut D es)) :=
  finish D hd D.n [] ⟨List.nodup_nil,by simp⟩ (by simpa using core_size hd []) (core_size hd [])

end PAK.External
