import SSSP.Local.RuntimeLocalGeneralConstruction
import SSSP.Local.RuntimeLocalLinkCount

/-! The fully executed general branch retains one link per produced state arc. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams

theorem constructRuntimeLocalGeneral_links_length (G : PosGraph) (hlarge : 2*(L G.n)^4<G.n) :
    (constructRuntimeLocalGeneral G hlarge).val.H.links.length=
      (constructRuntimeLocalGeneral G hlarge).val.D.M := by
  exact constructRuntimeLocalGeneralRetained_links_length G hlarge
end SSSP.Local
