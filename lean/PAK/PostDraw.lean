import PAK.PostDrawMap
import PAK.CorridorExpand

/-! # Planarity of the post graph, including isolated source vertices -/
namespace PAK.Geometry
open Lax366914 Geography Lax68.Planar Placement

/-- Embed each non-isolated site using a center and a tip of a corridor.
An extra matching supplies a base edge for every isolated site. -/
theorem posts_planar {D : Input} (hd : Subdivision.Degrees D)
    (hb : ∃ c, Bipartition D c) (hp : IsPlanar (underlying D)) :
    IsPlanar (postGraph D) :=
  posts_of_expansion hd hb (expand_planar _ (mode D) (mode_sym D) hp)

end PAK.Geometry
