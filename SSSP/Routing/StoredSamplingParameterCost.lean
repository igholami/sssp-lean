import SSSP.Routing.StoredSamplingParameters
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

theorem buildStoredSamplingParameters_cost (t : ℕ) (ht : 2≤t) :
    (buildStoredSamplingParameters t).cost ≤ 1000*uParam t := by
  have hu : 2≤uParam t :=uParam_ge_two ht
  have base : t+2≤2^uParam t :=Nat.le_pow_clog (by decide : 1<2) (t+2)
  have qplus : 16*t+1≤2^(uParam t+4) :=by
    rw [pow_add]
    norm_num
    omega
  have qsquare : (16*t)^2+1≤2^(2*uParam t+8) :=by
    have h:=Nat.pow_le_pow_left qplus 2
    rw [←pow_mul] at h
    have exponent : (uParam t+4)*2=2*uParam t+8 :=by omega
    rw [exponent] at h
    nlinarith only [h,Nat.zero_le t]
  have qp :=Nat.clog_le_of_le_pow qplus
  have qq :=Nat.clog_le_of_le_pow qsquare
  have te :=clog_TParam_le ht
  have he :=clog_HParam_le ht
  have ell :=ellParam_add_one_le ht
  have Tbound : TParam t≤2^(uParam t+2) :=by
    exact Nat.pow_le_pow_right (by decide : 1≤2) te
  have Tplus : TParam t+1≤2^(uParam t+3) :=by
    have positive : 1≤2^(uParam t+2) :=one_le_pow₀ (by decide : 1≤(2:ℕ))
    rw [show uParam t+3=(uParam t+2)+1 by omega,pow_succ]
    omega
  have Tp:=Nat.clog_le_of_le_pow Tplus
  have cte :=buildStoredTExponent_cost t
  have c1 :=wordMultiply_cost (16*t) (16*t)
  have c2 :=wordMultiply_cost ((16*t)^2) ((16*t)^2)
  have c3 :=wordMultiply_cost ((16*t)^4) (16*t)
  have ch :=wordClog_cost ((16*t)^5)
  have c4 :=wordMultiply_cost t (TParam t)
  have c5 :=wordMultiply_cost (t*TParam t) (TParam t)
  have ce :=wordClog_cost (t*(TParam t)^2)
  unfold buildStoredSamplingParameters
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_singleton]
  change (buildStoredTExponent t).cost+1+1+1+
    (wordMultiply (t <<< 4) (t <<< 4)).cost+
    (wordMultiply (wordMultiply (t <<< 4) (t <<< 4)).val
      (wordMultiply (t <<< 4) (t <<< 4)).val).cost+
    (wordMultiply (wordMultiply (wordMultiply (t <<< 4) (t <<< 4)).val
      (wordMultiply (t <<< 4) (t <<< 4)).val).val (t <<< 4)).cost+
    (wordClog _).cost+1+(wordMultiply t _).cost+(wordMultiply _ _).cost+
    (wordClog _).cost≤_
  simp only [wordMultiply_val,wordClog_correct,Nat.shiftLeft_eq,Nat.one_mul,
    (buildStoredTExponent t).val.property]
  have qeq : t*2^4=16*t :=by omega
  rw [qeq]
  have sq : 16*t*(16*t)=(16*t)^2 :=by ring
  have fourth : (16*t)^2*(16*t)^2=(16*t)^4 :=by ring
  have fifth : (16*t)^4*(16*t)=(16*t)^5 :=by ring
  simp only [sq,fourth,fifth]
  change (buildStoredTExponent t).cost+1+1+1+
    (wordMultiply (16*t) (16*t)).cost+
    (wordMultiply ((16*t)^2) ((16*t)^2)).cost+
    (wordMultiply ((16*t)^4) (16*t)).cost+
    (wordClog ((16*t)^5)).cost+1+
    (wordMultiply t (TParam t)).cost+
    (wordMultiply (t*TParam t) (TParam t)).cost+
    (wordClog (t*TParam t*TParam t)).cost≤_
  have product : t*TParam t*TParam t=t*(TParam t)^2 :=by ring
  rw [product]
  change (wordClog (t*(TParam t)^2)).cost≤8*ellParam t+4 at ce
  omega
end SSSP.Routing
