import EulerLean.Patch.HierarchySourceBoxImpulseRateC1
import EulerLean.Foundation.ContinuousIntegratedGronwall

/-!
# Actual original-time impulse growth under honest source-box geometry

Source printed43--44. The actual signed impulse has its genuine original
physical-time AC, rate L1 and closed FTC before any scalar comparison.
Actual source-box geometry and honest d-cores give the rate internally;
the existing continuous integral Gronwall gives the closed-time estimate.
The actual initial impulse is retained. No initial/current zero impulse,
endpoint ordinary derivative, norm derivative, assigned growth, phase
path, clock reset, variance cap or new scale is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceBoxImpulseGrowthC1
open Set Filter MeasureTheory Euler TransportMoment CorrectedEnergyStatic Vortex FullChartSmooth
open ConfigurationField CanonicalSpatialRescaling
open scoped ENNReal Topology

theorem bound {T q L δ:ℝ} (hT:0<T) (hq:3≤q) (hL:Real.log 8≤L)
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
    (Z:ℝ→Plane)
    (hcarrier:∀t∈Icc (0:ℝ) T,∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t x=0)
    (hCore:∀t∈Icc (0:ℝ) T,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (center (μ (n+1) i t)) (Scales.d q L (n+1))→μ (n+1) i t x=0)
    (hChart:∀t∈Icc (0:ℝ) T,∃p:Parameters,p.1∈smallSaddleBox ∧ ‖p.2.2‖≤1/16 ∧
      CenteredChart.axesCLM
        (fun i=>center (density (Scales.d q L (n+1)) 1 (μ (n+1) i t)))=inverseTuple p):
    let Γ:=Scales.Gamma q L (n+1)
    let d:=Scales.d q L (n+1)
    let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ (n+1))
    let u:=fun t=>canonicalVelocity (Ω t)
    let F:=fun t=>HierarchyExteriorFiniteGradient.field q L N (n+1) strength (fun j i=>μ j i t)
    let I:=centroid ω
    let R:=centroidRate ω F
    let H:=256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
    let M1:=64*Scales.h L^Scales.beta q
    let F0:=52*H*Γ*d^2
    (∀t∈Icc (0:ℝ) T,(fun x=>u t x-canonicalVelocity (ω t) x)=F t) ∧
    AbsolutelyContinuousOnInterval I 0 T ∧ ContDiffOn ℝ 1 I (Ioo 0 T) ∧
      ContinuousOn R (Icc 0 T) ∧ Integrable R ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
      (∀t∈Icc (0:ℝ) T,
        (∀i,Integrable (fun x:Plane=>μ (n+1) i t x • x) volume ∧
          Integrable (fun x:Plane=>μ (n+1) i t x • u t x) volume ∧
          Integrable (fun x:Plane=>μ (n+1) i t x • canonicalVelocity (ω t) x) volume ∧
          Integrable (fun x:Plane=>μ (n+1) i t x • F t x) volume) ∧
        Integrable (fun x:Plane=>ω t x • x) volume ∧
        Integrable (fun x:Plane=>ω t x • u t x) volume ∧
        Integrable (fun x:Plane=>ω t x • canonicalVelocity (ω t) x) volume ∧
        Integrable (fun x:Plane=>ω t x • F t x) volume ∧
        I t=(∑i:Fin 4,(Γ*strength i) • center (μ (n+1) i t)) ∧
        (∫x:Plane,ω t x • canonicalVelocity (ω t) x)=0 ∧ centroidRate ω u t=R t) ∧
      (∀t∈Ioo (0:ℝ) T,HasDerivAt I (R t) t) ∧
      (∀t∈Icc (0:ℝ) T,I t=I 0+∫s in 0..t,R s) ∧
      ∀t∈Icc (0:ℝ) T,‖I t‖≤(‖I 0‖+F0*t)*Real.exp (M1*t):=by
  dsimp only
  let Γ:=Scales.Gamma q L (n+1)
  let d:=Scales.d q L (n+1)
  let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ (n+1))
  let u:=fun t=>canonicalVelocity (Ω t)
  let F:=fun t=>HierarchyExteriorFiniteGradient.field q L N (n+1) strength (fun j i=>μ j i t)
  let I:=centroid ω
  let R:=centroidRate ω F
  let H:=256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
  let M1:=64*Scales.h L^Scales.beta q
  let F0:=52*H*Γ*d^2
  obtain ⟨hField,hAC,hC1,hRC,hRI,hCurrent,hJet,hFTC⟩:=
    HierarchySignedImpulseDynamicsC1.at_index hT hnN hflow hΩtr hΩ1 hΩTop
      μ μ₀ htr hInit h1 hTop hCS hμ
  have hM1:0≤M1:=mul_nonneg (by norm_num : (0:ℝ)≤64)
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hH:0≤H:=mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤256)
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
    (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le
  have hF0:0≤F0:=mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤52) hH)
    (Scales.Gamma_pos q L (n+1)).le) (sq_nonneg d)
  have hRate (t:ℝ) (ht:t∈Ioo (0:ℝ) T):‖R t‖≤M1*‖I t‖+F0:=by
    have htC:t∈Icc (0:ℝ) T:=Ioo_subset_Icc_self ht
    obtain ⟨p,hp,hξ,hCp⟩:=hChart t htC
    obtain ⟨_,_,_,_,_,_,_,_,_,hBound⟩:=
      HierarchySourceBoxImpulseRateC1.at_time hT hq hL hScale hδ hδmax hnN
        hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
        t ht (Z t) (hcarrier t htC) p hp hξ hCp (hCore t htC)
    change ‖deriv I t‖≤M1*‖I t‖+F0 at hBound
    rw [(hJet t ht).deriv] at hBound
    exact hBound
  have hRateAE:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),‖R t‖≤M1*‖I t‖+F0:=
    (ae_restrict_mem measurableSet_Ioo).mono (fun t ht=>hRate t ht)
  have hRateClosed:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),‖R t‖≤M1*‖I t‖+F0:=by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hRateAE
  have hIC:ContinuousOn I (Icc (0:ℝ) T):=hAC.continuousOn.mono Icc_subset_uIcc
  let D:ℝ→ℝ:=fun t=>‖I t‖
  have hDC:ContinuousOn D (Icc (0:ℝ) T):=hIC.norm
  have hDI:IntervalIntegrable D volume 0 T:=hDC.intervalIntegrable_of_Icc hT.le
  have hDom:IntervalIntegrable (fun t=>M1*D t+F0) volume 0 T:=
    (hDI.const_mul M1).add intervalIntegrable_const
  have hRIT:IntervalIntegrable R volume 0 T:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hRI
  have hIntegral (t:ℝ) (ht:t∈Icc (0:ℝ) T):D t≤D 0+∫s in 0..t,M1*D s+F0:=by
    have hSub:uIcc (0:ℝ) t⊆uIcc 0 T:=by
      simpa only [uIcc_of_le ht.1,uIcc_of_le hT.le] using Icc_subset_Icc le_rfl ht.2
    have hNormI:IntervalIntegrable (fun s=>‖R s‖) volume 0 t:=(hRIT.mono_set hSub).norm
    have hDomI:IntervalIntegrable (fun s=>M1*D s+F0) volume 0 t:=hDom.mono_set hSub
    have hCompare:=intervalIntegral.integral_mono_ae_restrict ht.1 hNormI hDomI
      (hRateClosed.filter_mono (ae_mono
        (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)))
    calc
      D t=‖I 0+∫s in 0..t,R s‖:=congrArg norm (hFTC t ht)
      _≤‖I 0‖+‖∫s in 0..t,R s‖:=norm_add_le _ _
      _≤‖I 0‖+∫s in 0..t,‖R s‖:=add_le_add le_rfl
        (intervalIntegral.norm_integral_le_integral_norm ht.1)
      _≤D 0+∫s in 0..t,M1*D s+F0:=add_le_add le_rfl hCompare
  have hGrowth:=ContinuousIntegratedGronwall.bound hT.le hM1 hDC
    (f:=fun _=>F0) intervalIntegrable_const (Eventually.of_forall fun _=>hF0) hIntegral
  refine ⟨hField,hAC,hC1,hRC,hRI,hCurrent,hJet,hFTC,?_⟩
  intro t ht
  simpa only [D,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t F0]
    using hGrowth t ht

end EulerLean.Patch.HierarchySourceBoxImpulseGrowthC1
