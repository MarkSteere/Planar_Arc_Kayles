import PAK.SiteDrawing
import PAK.AssembleSite
import PAK.Assemble
import PAK.PostDraw
import PAK.SplitDraw
import PAK.SplitDrawBoard
import PAK.LimbDegree

/-! Straight-line planarity for the actual, unpadded board. -/
namespace PAK
open Lax366914 Lax68.Planar Subdivision

/-- The local statement proposed in checkpoint 3, including the missing entrance. -/
theorem site_drawing : SiteDraft.siteStatement :=
  SiteDraft.from_ordinary (fun _ hh => Geometry.Site.ordinary hh)

namespace Core

variable (D : Geography.Input)

/-- No restriction on the choice of site labels is needed for the drawing. -/
theorem board_planar (c : Fin D.n → Bool)
    (hd : Degrees D) (hb : ∃ b, Geography.Bipartition D b)
    (hp : IsPlanar (Geography.underlying D)) : IsPlanar (boardGraph D c) :=
  Geometry.board_of_posts c (fun _ hh => Geometry.Site.ordinary hh)
    (Geometry.posts_planar hd hb hp)

/-- Any permitted list of subdivisions, including the empty list. -/
theorem prepared_planar (es : List (Geography.Edge D.n))
    (hd : Degrees D) (hb : ∃ c, Geography.Bipartition D c)
    (hp : IsPlanar (Geography.underlying D)) (hn : es.Nodup)
    (he : ∀ e ∈ es, D.arc e.1 e.2 ∧ Geography.indegree D e.2 = 2) :
    ∀ b, IsPlanar (boardGraph (splitList D es) b) := by
  obtain ⟨deg,bip,_⟩ := splitList_correct D es hd hb hn he
  exact fun b => board_planar _ b deg bip (splitList_planar D es hp hb hn he)

end Core
end PAK
