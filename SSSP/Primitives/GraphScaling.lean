import SSSP.Local.OwnerDecomposition
import SSSP.Primitives.ScaledRegisters
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model SSSP.Local

noncomputable def scaledMultigraph (G : Multigraph) (scale : ℝ) (hscale : 0≤scale) : Multigraph :=
 {G with w:=fun e=>scale*G.w e,w_nonneg:=fun e=>mul_nonneg hscale (G.w_nonneg e)}

def scaleGraphWalk {G : Multigraph} (scale : ℝ) (hscale : 0≤scale) :
 ∀{u v},G.Walk u v → (scaledMultigraph G scale hscale).Walk u v
 | _,_,.nil u => @Multigraph.Walk.nil (scaledMultigraph G scale hscale) u
 | _,_,.cons e he tail => @Multigraph.Walk.cons (scaledMultigraph G scale hscale) _ _ _ e he (scaleGraphWalk scale hscale tail)

def unscaleGraphWalk {G : Multigraph} (scale : ℝ) (hscale : 0≤scale) :
 ∀{u v},(scaledMultigraph G scale hscale).Walk u v → G.Walk u v
 | _,_,.nil u => @Multigraph.Walk.nil G u
 | _,_,.cons e he tail => @Multigraph.Walk.cons G _ _ _ e he (unscaleGraphWalk scale hscale tail)

theorem scaleGraphWalk_len {G : Multigraph} (scale : ℝ) (hscale : 0≤scale) :
 ∀{u v : Fin G.n} (p : G.Walk u v), (scaleGraphWalk scale hscale p).len=scale*p.len
 | _,_,.nil _ => by simp [scaleGraphWalk,Multigraph.Walk.len]
 | _,_,.cons e he tail => by
   change scale*G.w e+(scaleGraphWalk scale hscale tail).len=scale*(G.w e+tail.len)
   rw [scaleGraphWalk_len scale hscale tail]
   ring

theorem unscaleGraphWalk_len {G : Multigraph} (scale : ℝ) (hscale : 0≤scale) :
 ∀{u v : Fin G.n} (p : (scaledMultigraph G scale hscale).Walk u v),
 p.len=scale*(unscaleGraphWalk scale hscale p).len
 | _,_,.nil _ => by simp [unscaleGraphWalk,Multigraph.Walk.len]
 | _,_,.cons e he tail => by
   change scale*G.w e+tail.len=scale*(G.w e+(unscaleGraphWalk scale hscale tail).len)
   rw [unscaleGraphWalk_len scale hscale tail]
   ring

noncomputable def scaledPosGraph (G : PosGraph) (shift : ℕ) : PosGraph where
 toMultigraph := scaledMultigraph G.toMultigraph ((2:ℝ)^shift) (by positivity)
 n_pos := G.n_pos
 w_pos := fun e=>mul_pos (by positivity) (G.w_pos e)
 connected := fun u v=>by
   obtain ⟨p⟩ := G.connected u v
   exact ⟨scaleGraphWalk _ _ p⟩

theorem scaledPosGraph_dist (G : PosGraph) (shift : ℕ) (u v : Fin G.n) :
 (scaledPosGraph G shift).dist u v = (((2:ℝ)^shift : ℝ) : WithTop ℝ)*G.dist u v := by
 let scale : ℝ := 2^shift
 have hs : 0<scale := by positivity
 obtain ⟨d,hd,hd0,⟨p,hp⟩,hmin⟩ := G.dist_eq_coe_of_reachable (G.connected u v)
 obtain ⟨e,he,he0,⟨q,hq⟩,hmin'⟩ := (scaledPosGraph G shift).dist_eq_coe_of_reachable
   ((scaledPosGraph G shift).connected u v)
 have hu : e≤scale*d := by
   calc
    e≤(scaleGraphWalk scale hs.le p).len := hmin' _
    _=scale*p.len := scaleGraphWalk_len scale hs.le p
    _=scale*d := congrArg (fun x=>scale*x) hp
 have hl : scale*d≤e := by
   calc
    scale*d≤scale*(unscaleGraphWalk (G := G.toMultigraph) scale hs.le q).len :=
      mul_le_mul_of_nonneg_left (hmin _) hs.le
    _=q.len := (unscaleGraphWalk_len (G := G.toMultigraph) scale hs.le q).symm
    _=e := hq
 have eq : e=scale*d := le_antisymm hu hl
 rw [hd,he,eq,← WithTop.coe_mul]

noncomputable def scaleWeightList {m : ℕ} (shift : ℕ) (source : Fin m → ℝ) :
 List (Fin m) → (Fin m → ℝ) → Comp (Fin m → ℝ)
 | [],out => Comp.pure out
 | e::es,out => Comp.bind (Comp.emit .arrayRead (source e)) fun raw =>
   Comp.bind (Comp.doubleReal shift raw) fun encoded =>
   Comp.bind (Comp.emit .arrayWrite (Function.update out e encoded)) fun next =>
     scaleWeightList shift source es next

theorem scaleWeightList_cost {m : ℕ} (shift : ℕ) (source : Fin m → ℝ)
 (es : List (Fin m)) (out : Fin m → ℝ) :
 (scaleWeightList shift source es out).cost=(5*shift+4)*es.length := by
 induction es generalizing out with
 | nil => simp [scaleWeightList]
 | cons e es ih =>
   simp only [scaleWeightList,Comp.bind_cost',Comp.emit_cost,Comp.doubleReal_cost,ih,List.length_cons]
   ring

theorem unscaleGraphWalk_geodesic (G : PosGraph) (shift : ℕ)
 {u v : Fin G.n} (q : (scaledPosGraph G shift).Walk u v)
 (hq : (scaledPosGraph G shift).dist u v=(q.len : WithTop ℝ)) :
 G.dist u v=((unscaleGraphWalk (G := G.toMultigraph) ((2:ℝ)^shift) (by positivity) q).len : WithTop ℝ) := by
 obtain ⟨d,hd,hd0,⟨p,hp⟩,hmin⟩ := G.dist_eq_coe_of_reachable (G.connected u v)
 have h : (((2:ℝ)^shift * (unscaleGraphWalk (G := G.toMultigraph)
     ((2:ℝ)^shift) (by positivity) q).len : ℝ) : WithTop ℝ)=(((2:ℝ)^shift*d : ℝ) : WithTop ℝ) := by
   calc
    _=(q.len : WithTop ℝ) := congrArg (fun x : ℝ=>(x : WithTop ℝ)) (unscaleGraphWalk_len _ _ q).symm
    _=(scaledPosGraph G shift).dist u v := hq.symm
    _=(((2:ℝ)^shift : ℝ) : WithTop ℝ)*G.dist u v := scaledPosGraph_dist G shift u v
    _=_ := by rw [hd,WithTop.coe_mul]
 have hr := WithTop.coe_inj.mp h
 have hs : (0:ℝ)<2^shift := by positivity
 have he : (unscaleGraphWalk (G := G.toMultigraph) ((2:ℝ)^shift) (by positivity) q).len=d := by nlinarith
 rw [he,hd]

theorem scaleWeightList_correct {m : ℕ} (shift : ℕ) (source : Fin m → ℝ)
 (es : List (Fin m)) (out : Fin m → ℝ)
 (hi : ∀e,e∉es → out e=(2:ℝ)^shift*source e) :
 (scaleWeightList shift source es out).val=fun e=>(2:ℝ)^shift*source e := by
 induction es generalizing out with
 | nil => funext e; exact hi e (by simp)
 | cons e es ih =>
   simp only [scaleWeightList,Comp.bind_val',Comp.emit_val,Comp.doubleReal_val]
   apply ih
   intro f hf
   by_cases he : f=e
   · subst f; exact Function.update_self _ _ _
   · rw [Function.update_of_ne he]
     exact hi f (by simp [he,hf])

noncomputable def buildScaledPosGraph (G : PosGraph) (shift : ℕ) :
 Comp {actual : PosGraph // actual=scaledPosGraph G shift} :=
 Comp.bind (Comp.emit .realZero (0:ℝ)) fun zero =>
 Comp.bind (Comp.emitN .arrayWrite G.m (fun _=>zero)) fun initial =>
 let run := scaleWeightList shift G.w (List.finRange G.m) initial
 have hw : run.val=(fun e=>(2:ℝ)^shift*G.w e) :=
   scaleWeightList_correct shift G.w _ initial (fun e he=>False.elim (he (List.mem_finRange e)))
 let base : Multigraph := {G.toMultigraph with
   w := run.val
   w_nonneg := by intro e; rw [hw]; exact mul_nonneg (by positivity) (G.w_nonneg e)}
 have hb : base=(scaledPosGraph G shift).toMultigraph := by
   dsimp only [base,scaledPosGraph,scaledMultigraph]
   simp only [hw]
 let actual : PosGraph := {
   toMultigraph := base
   n_pos := G.n_pos
   w_pos := by intro e; change 0<run.val e; rw [hw]; exact mul_pos (by positivity) (G.w_pos e)
   connected := hb.symm ▸ (scaledPosGraph G shift).connected
 }
 have he : actual=scaledPosGraph G shift := by
   dsimp only [actual]
   simp only [hb]
 {val := ⟨actual,he⟩,trace := run.trace}

theorem buildScaledPosGraph_cost (G : PosGraph) (shift : ℕ) :
 (buildScaledPosGraph G shift).cost=(5*shift+5)*G.m+1 := by
 unfold buildScaledPosGraph
 rw [Comp.bind_cost',Comp.bind_cost']
 simp only [Comp.emit_cost,Comp.emitN_cost]
 change 1+(G.m+(scaleWeightList shift G.w (List.finRange G.m) _).cost)=_
 rw [scaleWeightList_cost,List.length_finRange]
 ring

attribute [reducible] scaledMultigraph scaledPosGraph

end SSSP.Primitives
