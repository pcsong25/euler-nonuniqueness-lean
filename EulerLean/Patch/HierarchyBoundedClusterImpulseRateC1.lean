import EulerLean.Patch.HierarchySignedImpulseRemainderC1
import EulerLean.Patch.SourceProbabilityMoments

/-!
# Actual impulse rate of a bounded hierarchy cluster

Printed43--44. Original canonical transport derives current probabilities
and genuine weighted first rows before physical geometry is used. Honest
actual centroid diameter and d-core carriers give both neutral midpoint
bounds and all four variance bounds. The original grouped impulse jet,
remote Hessian and actual remote gradient are derived internally.
No chart, incoming gradient/Hessian/rate/growth, current-zero impulse,
phase path, isolated trajectory, new factory or scale is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyBoundedClusterImpulseRateC1
open Set Filter MeasureTheory Euler TransportMoment CorrectedEnergyStatic Vortex
open ConfigurationField CanonicalSpatialRescaling
open scoped ENNReal Topology

theorem at_time {T q L δ:ℝ} (hT:0<T) (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64) {n N:ℕ} (hnN:n+1≤N)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun s=>canonicalVelocity (Ω s)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀j≤N,∀i,Flow.ExactTransportOn T (μ j i) (μ₀ j i) X)
    (hInit:Ω₀=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1:∀j≤N,∀i,MemLp (μ₀ j i) 1 volume)
    (hTop:∀j≤N,∀i,MemLp (μ₀ j i) ⊤ volume)
    (hpos:∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ j i x)
    (hmass:∀j≤N,∀i,(∫x:Plane,μ₀ j i x)=1)
    (hCS:∀i,HasCompactSupport (μ₀ (n+1) i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ (n+1) i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (Z:Plane)
    (hcarrier:∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t x=0):
    let Γ:=Scales.Gamma q L (n+1)
    let d:=Scales.d q L (n+1)
    let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ (n+1))
    let F:=fun s=>HierarchyExteriorFiniteGradient.field q L N (n+1) strength (fun j i=>μ j i s)
    let I:=TransportMoment.centroid ω
    let b:=fun i=>center (μ (n+1) i t)
    let c:=SourceRigidResidual.mean b
    let H:=256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
    ∀Cgeom:ℝ,0≤Cgeom→
    (∀i j:Fin 4,‖b i-b j‖≤2*Cgeom*d)→
    (∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (b i) d→μ (n+1) i t x=0)→
    (∀i,Integrable (fun x:Plane=>μ (n+1) i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ (n+1) i t) x • x) volume ∧
      center (density d 1 (μ (n+1) i t))=d⁻¹ • b i) ∧
    (‖GeneralPairs.d₁ b‖≤2*Cgeom*d ∧ ‖GeneralPairs.m₁ b-c‖≤Cgeom*d ∧
      ‖GeneralPairs.d₂ b‖≤2*Cgeom*d ∧ ‖GeneralPairs.m₂ b-c‖≤Cgeom*d) ∧
    (∀i,Integrable (fun x:Plane=>μ (n+1) i t x*‖x-b i‖^2) volume ∧
      0≤variance (μ (n+1) i t) ∧ variance (μ (n+1) i t)≤d^2) ∧
    (∑i:Fin 4,variance (μ (n+1) i t))≤4*d^2 ∧
    HasDerivAt I (centroidRate ω F t) t ∧
    ‖fderiv ℝ (F t) c‖≤64*Scales.h L^Scales.beta q ∧
    ‖deriv I t-fderiv ℝ (F t) c (I t)‖≤H*Γ*(12*Cgeom^2+4)*d^2 ∧
    ‖deriv I t‖≤‖fderiv ℝ (F t) c‖*‖I t‖+H*Γ*(12*Cgeom^2+4)*d^2 ∧
    ‖deriv I t‖≤64*Scales.h L^Scales.beta q*‖I t‖+H*Γ*(12*Cgeom^2+4)*d^2:=by
  dsimp only
  classical
  let Γ:=Scales.Gamma q L (n+1)
  let d:=Scales.d q L (n+1)
  let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ (n+1))
  let F:=fun s=>HierarchyExteriorFiniteGradient.field q L N (n+1) strength (fun j i=>μ j i s)
  let I:=TransportMoment.centroid ω
  let b:=fun i=>center (μ (n+1) i t)
  let c:=SourceRigidResidual.mean b
  let H:=256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
  intro Cgeom hCgeom hDiam hCore
  have htC:t∈Icc (0:ℝ) T:=Ioo_subset_Icc_self ht
  have hd:0<d:=Scales.d_pos q L (n+1)
  have hΓ:0<Γ:=Scales.Gamma_pos q L (n+1)
  have hH:0≤H:=mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤256)
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
    (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le
  have hNow1 (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (h1 j hj i) t htC).1
  have hNowTop (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (hTop j hj i) t htC).1
  have hProb (j:ℕ) (hj:j≤N) (i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t htC)
      (htr j hj i t htC) (memLp_one_iff_integrable.mp (h1 j hj i)) (hpos j hj i)
  have hMass (j:ℕ) (hj:j≤N) (i:Fin 4):(∫x:Plane,μ j i t x)=1:=
    (hProb j hj i).2.2.trans (hmass j hj i)
  have hMom (i:Fin 4):=SourceProbabilityMoments.centroid hd (hNowTop (n+1) hnN i)
    (hcarrier (n+1) hnN i)
  have hQ:GeneralPairs.q b=((b 0-b 1)+(b 2-b 3))/2:=by
    dsimp only [GeneralPairs.q,GeneralPairs.m₁,GeneralPairs.m₂];ring
  have hQBound:‖GeneralPairs.q b‖≤2*Cgeom*d:=by
    rw [hQ,norm_div]
    norm_num only [Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact ((norm_add_le _ _).trans (add_le_add (hDiam 0 1) (hDiam 2 3))).trans_eq (by ring)
  have hMid1:GeneralPairs.m₁ b-c=GeneralPairs.q b/2:=by
    dsimp only [GeneralPairs.m₁,GeneralPairs.q,GeneralPairs.m₂,c,SourceRigidResidual.mean,Vortex.centroid];ring
  have hMid2:GeneralPairs.m₂ b-c=-(GeneralPairs.q b/2):=by
    dsimp only [GeneralPairs.m₁,GeneralPairs.q,GeneralPairs.m₂,c,SourceRigidResidual.mean,Vortex.centroid];ring
  have hMidBound1:‖GeneralPairs.m₁ b-c‖≤Cgeom*d:=by
    rw [hMid1,norm_div]
    norm_num only [Complex.norm_ofNat]
    linarith only [hQBound]
  have hMidBound2:‖GeneralPairs.m₂ b-c‖≤Cgeom*d:=by
    rw [hMid2,norm_neg,norm_div]
    norm_num only [Complex.norm_ofNat]
    linarith only [hQBound]
  have hBase:=HierarchySignedImpulseRemainderC1.at_time hT hq hL hδ hδmax hnN
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ t ht Z hcarrier
  have hVar (i:Fin 4):Integrable (fun x:Plane=>μ (n+1) i t x*‖x-b i‖^2) volume ∧
      0≤variance (μ (n+1) i t) ∧ variance (μ (n+1) i t)≤d^2:=by
    have hI:Integrable (fun x:Plane=>μ (n+1) i t x*‖x-b i‖^2) volume:=(hBase.1 i).2.2
    have hPos:∀ᵐx∂(volume:Measure Plane),0≤μ (n+1) i t x:=(hProb (n+1) hnN i).2.1
    have hBound:∀ᵐx∂(volume:Measure Plane),μ (n+1) i t x*‖x-b i‖^2≤μ (n+1) i t x*d^2:=by
      filter_upwards [hPos,hCore i] with x hx hcx
      by_cases hin:x∈Metric.closedBall (b i) d
      · have hn:‖x-b i‖≤d:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hin
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hx
      · simp only [hcx hin,zero_mul,le_refl]
    refine ⟨hI,integral_nonneg_of_ae (hPos.mono fun x hx=>mul_nonneg hx (sq_nonneg _)),?_⟩
    have hh:=integral_mono_ae hI ((memLp_one_iff_integrable.mp (hNow1 (n+1) hnN i)).mul_const _) hBound
    simpa only [variance,b,integral_mul_const,hMass (n+1) hnN i,one_mul] using hh
  have hSumVar:(∑i:Fin 4,variance (μ (n+1) i t))≤4*d^2:=by
    calc
      _≤∑i:Fin 4,d^2:=Finset.sum_le_sum fun i _=>(hVar i).2.2
      _=4*d^2:=by simp
  have hProduct (i j:Fin 4) (hMid:‖(b i+b j)/2-c‖≤Cgeom*d):
      ‖b i-b j‖*(‖(b i+b j)/2-c‖+‖b i-b j‖)≤6*Cgeom^2*d^2:=by
    exact (mul_le_mul (hDiam i j) (add_le_add hMid (hDiam i j))
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans_eq (by ring)
  have hCost:‖GeneralPairs.d₁ b‖*(‖GeneralPairs.m₁ b-c‖+‖GeneralPairs.d₁ b‖)+
      ‖GeneralPairs.d₂ b‖*(‖GeneralPairs.m₂ b-c‖+‖GeneralPairs.d₂ b‖)+
      (∑i:Fin 4,variance (μ (n+1) i t))≤(12*Cgeom^2+4)*d^2:=
    (add_le_add (add_le_add (hProduct 0 2 hMidBound1) (hProduct 1 3 hMidBound2)) hSumVar).trans_eq (by ring)
  have hRemainder:‖deriv I t-fderiv ℝ (F t) c (I t)‖≤H*Γ*(12*Cgeom^2+4)*d^2:=
    hBase.2.2.trans ((mul_le_mul_of_nonneg_left hCost (mul_nonneg hH hΓ.le)).trans_eq (by ring))
  have hCenters (i:Fin 4):b i∈Metric.closedBall (Z+(Scales.R L (n+1):Plane)) (δ*Scales.R L (n+1)):=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall (hNow1 (n+1) hnN i)
      (hNowTop (n+1) hnN i) (hProb (n+1) hnN i).2.1 (hMass (n+1) hnN i)
      (mul_pos hδ (Scales.R_pos L (n+1))).le (hcarrier (n+1) hnN i)).2.2
  have hMean:c∈Metric.closedBall (Z+(Scales.R L (n+1):Plane)) (2*δ*Scales.R L (n+1)):=by
    apply Metric.closedBall_subset_closedBall _ (NeutralClusterVelocityTaylor.mean_mem_closedBall b hCenters)
    have hh:=mul_nonneg hδ.le (Scales.R_pos L (n+1)).le
    linarith only [hh]
  have hAbs (i:Fin 4):|strength i|=1:=by fin_cases i <;> norm_num [strength]
  have hGradient:=HierarchyExteriorFiniteGradient.gradient_bound hq hL hScale hδ.le hδmax hnN strength hAbs
    (fun j i=>μ j i t) Z c (fun j hj i=>memLp_one_iff_integrable.mp (hNow1 j hj i))
    (fun j hj i=>(hProb j hj i).2.1) hMass hcarrier hMean
  have hRate:‖deriv I t‖≤‖fderiv ℝ (F t) c‖*‖I t‖+H*Γ*(12*Cgeom^2+4)*d^2:=by
    calc
      _=‖(deriv I t-fderiv ℝ (F t) c (I t))+fderiv ℝ (F t) c (I t)‖:=
        congrArg norm (sub_add_cancel _ _).symm
      _≤‖deriv I t-fderiv ℝ (F t) c (I t)‖+‖fderiv ℝ (F t) c (I t)‖:=norm_add_le _ _
      _≤H*Γ*(12*Cgeom^2+4)*d^2+‖fderiv ℝ (F t) c‖*‖I t‖:=
        add_le_add hRemainder (ContinuousLinearMap.le_opNorm _ _)
      _=_:=add_comm _ _
  refine ⟨fun i=>hMom i,⟨hDiam 0 2,hMidBound1,hDiam 1 3,hMidBound2⟩,
    hVar,hSumVar,hBase.2.1,hGradient.2.2,hRemainder,hRate,?_⟩
  exact hRate.trans (add_le_add
    (mul_le_mul_of_nonneg_right hGradient.2.2 (norm_nonneg (I t))) le_rfl)

end EulerLean.Patch.HierarchyBoundedClusterImpulseRateC1
