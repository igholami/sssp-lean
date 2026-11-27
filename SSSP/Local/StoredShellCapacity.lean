import SSSP.Local.StoredNativeShellPreparation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {input : StoredRadialCoordinateInput P}

theorem buildStoredShellForest_native_capacity (data : StoredNearComponents P input)
    (near : StoredNearForest P) (v : Fin G.n) :
    P.nativeShell v<((buildStoredShellForest P data near).val.grids
      ((buildStoredShellForest P data near).val.component v)).size := by
  let anchors:=buildDependentTable (readStoredNearAnchor P data)
  let grids:=buildStoredShellGridFamily P.logK (fun c =>(anchors.val c).val)
    (fun c =>(data.members.members c).size)
  have hs:=(grids.val (data.components.representative v)).size_eq
  have hb:=(buildStoredShellForest P data near).val.native_bound P v
  change P.nativeShell v≤2*near.forest.depth v at hb
  have hd:=StoredNearForest.depth_component data near v
  unfold buildStoredShellForest
  change P.nativeShell v<(grids.val (data.components.representative v)).grid.size
  rw [hs]
  omega

end SSSP.Local
