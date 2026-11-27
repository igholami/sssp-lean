import SSSP.Local.StoredLocalSmallResult
import SSSP.Local.SmallStoredForestCost
import SSSP.Local.SmallBranchBudget

/-! The actual bounded branch meets the paper's linear local bound. Sorting
selected MST edges costs O(n log n), absorbed by the checked bounded-n regime. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

theorem constructLocalSmallStored_cost_le (G : PosGraph) (hsmall : G.n≤2*(L G.n)^4) :
    ((constructLocalSmallStored G).cost:ℝ)≤30000*((G.m:ℝ)+(G.n:ℝ)) := by
  have hfinal:=constructLocalSmallStored_cost G
  have hforest:=buildSmallStoredForest_cost G
  have hselection:=buildMSTSelection_cost_extra G.toMultigraph G.connected G.n_pos
  have hmst:=buildMST_cost G.toMultigraph G.connected G.n_pos
  have hfinalR : ((constructLocalSmallStored G).cost:ℝ)≤((buildSmallStoredForest G).cost:ℝ)+52*(G.m:ℝ)+65*(G.n:ℝ)+2 := by
    exact_mod_cast hfinal
  have hforestR : ((buildSmallStoredForest G).cost:ℝ)≤((buildMSTSelection G.toMultigraph G.connected G.n_pos).cost:ℝ)+
      70*(Nat.clog 2 (G.n+2):ℝ)*(G.n:ℝ)+3*(G.n:ℝ)*(ufB1 G.n:ℝ)+726*(G.n:ℝ)+2 := by
    exact_mod_cast hforest
  have hselectionR : ((buildMSTSelection G.toMultigraph G.connected G.n_pos).cost:ℝ)≤
      ((buildMST G.toMultigraph G.connected G.n_pos).cost:ℝ)+13*(G.m:ℝ) := by
    exact_mod_cast hselection
  have hlog : (Nat.clog 2 (G.n+2):ℝ)≤42 := by
    have old:=smallBranch_clog_le G.n hsmall
    have level : L G.n≤1026 :=old
    have power:=Nat.pow_le_pow_left level 4
    have sizeBound : G.n+2≤2^42 :=by
      calc
        G.n+2≤2*(L G.n)^4+2 :=Nat.add_le_add_right hsmall 2
        _ ≤2*1026^4+2 :=by omega
        _ ≤2^42 :=by norm_num
    exact_mod_cast Nat.clog_le_of_le_pow sizeBound
  have huf : (ufB1 G.n:ℝ)≤4 := by exact_mod_cast smallBranch_ufB1_le_four G.n hsmall
  have htau : tau G.n≤6 := smallBranch_tau_le G.n hsmall
  have hn : 1≤(G.n:ℝ) := by exact_mod_cast G.n_pos
  have hm : 0≤(G.m:ℝ) := Nat.cast_nonneg _
  have hn0 : 0≤(G.n:ℝ) := Nat.cast_nonneg _
  have hlogterm : 70*(Nat.clog 2 (G.n+2):ℝ)*(G.n:ℝ)≤70*42*(G.n:ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hn0
  have hufterm : 3*(G.n:ℝ)*(ufB1 G.n:ℝ)≤3*(G.n:ℝ)*4 :=
    mul_le_mul_of_nonneg_left huf (by positivity)
  have htauterm : (G.n:ℝ)*tau G.n≤(G.n:ℝ)*6 := mul_le_mul_of_nonneg_left htau hn0
  change ((buildMST G.toMultigraph G.connected G.n_pos).cost:ℝ)≤2000*((G.m:ℝ)+(G.n:ℝ)*tau G.n) at hmst
  nlinarith only [hfinalR,hforestR,hselectionR,hmst,hlogterm,hufterm,htauterm,hn,hm]
end SSSP.Local
