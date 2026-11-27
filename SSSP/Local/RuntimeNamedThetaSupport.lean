import SSSP.Local.RuntimeNamedSupportPrelude
import SSSP.Local.NamedStateAttachmentBounds
import SSSP.Local.NamedSupportLookup

/-! Every finite stored θ value lies in the support addressed by its actual
retained LCA name. All existential rows below occur only in proof fields. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

namespace RuntimeNamedSupportPrelude
variable (p : RuntimeNamedSupportPrelude G T data computed)

theorem positive_name (name : Fin p.index.size) (hp : 0 < p.index.index.height name) :
    name∈p.supports.map NamedSupportRow.name := by
  rw [p.support_names]
  exact List.mem_filter.mpr ⟨List.mem_finRange name,by simpa using hp⟩

theorem theta_support (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n)
    (v : Fin computed.prepared.packing.arrays.inverse.size)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ)
    (h : p.stateNames.names v=some (record,name,key)) :
    ∃hv : name∈p.supports.map NamedSupportRow.name,
      p.catalogue.supports[(p.catalogue.nameIndex name hv).val].1 ≤ record.1 ∧
      record.1 ≤ p.catalogue.supports[(p.catalogue.nameIndex name hv).val].2 := by
  obtain ⟨hpos,hlo,hhi,hkey⟩:=namedStateAttachment_bounds G T data.decomp hmst hlarge p.stateNames v record name key h
  have hv:=p.positive_name name (by rwa [hkey])
  refine ⟨hv,?_⟩
  obtain ⟨row,hr,hn,hs⟩:=p.catalogue.support_at_name name hv
  rw [hs]
  have hk : p.index.index.height row.name=key :=by rw [hn,hkey]
  constructor
  · exact row.lower_le_key.trans (by rwa [hk])
  · rw [row.upper_eq,hk]
    have hN : (1 : ℝ) ≤ G.n :=by exact_mod_cast G.n_pos
    have hp : (G.n : ℝ)^8 ≤ (G.n : ℝ)^16 :=pow_le_pow_right₀ hN (by omega)
    exact hhi.trans (mul_le_mul_of_nonneg_right hp hpos.le)

end RuntimeNamedSupportPrelude
end SSSP.Local
