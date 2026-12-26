import PAK.KeyTone
import PAK.KeySink
import PAK.KeySplit

/-! Every valid source admits a prepared graph with the stated descriptor
layout. The choice between the two operations is made on the original input. -/
namespace PAK.Keys
open Lax366914.Geography PAK.LocalPlan PAK.Subdivision

theorem exists_layout (D : Input) (h : Valid D) :
    ∃ G, Plan D G ∧ Nonempty (Layout D G) := by
  have hd := Reduction.degrees_of_valid h
  by_cases hs : splitting D
  · obtain ⟨es,scan⟩ := exists_scan D
    have ht : ∃ j, indegree D j = 2 := by
      obtain ⟨j,i,p⟩ := hs
      exact ⟨j,((eligible hd scan).2 (i,j) ((scan.2 i j).mpr p)).2⟩
    exact ⟨splitList D es,.inl ⟨ht,es,scan,rfl⟩,layout_split D hd hs es scan⟩
  · have hi := no_double hs
    obtain ⟨v,hv,hsink⟩ := least_sink (Sink.exists_sink D hd.1 hi)
    exact ⟨Sink.extend D v,.inr ⟨hi,v,hv,rfl⟩,layout_sink D hs v hsink⟩

end PAK.Keys
