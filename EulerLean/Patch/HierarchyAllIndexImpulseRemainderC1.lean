import EulerLean.Patch.HierarchySignedImpulseDynamicsC1
import EulerLean.Patch.SourceGroupedImpulseRemainder
import EulerLean.Patch.HierarchyExteriorCoarseHessian
import EulerLean.Vortex.SourceRigidResidual
import EulerLean.Euler.ActiveTransportTransfer

/-!
# Actual signed-impulse pair remainder at every hierarchy index

Source printed30--32,43--44. The actual coarse Hessian at the SAME observed
radius covers index zero as well as all inner sources. Original canonical
transport gives the genuine generated impulse jet, and current probability
and honest macro carriers give ONE convex Taylor region. Both neutral-pair
products and all actual variances remain. The separate positive-index
sharp estimate is unchanged; no previous radius is invented at index zero.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyAllIndexImpulseRemainderC1
open Set Filter MeasureTheory Euler TransportMoment CorrectedEnergyStatic Vortex
open ConfigurationField
open scoped ENNReal Topology

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

theorem at_time {T q L δ:ℝ} (hT:0<T) (hq:3≤q) (hL:Real.log 8≤L)
    (hδ:0<δ) (hδmax:δ≤1/64) {m N:ℕ} (hmN:m≤N)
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
    (hCS:∀i,HasCompactSupport (μ₀ m i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ m i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (Z:Plane)
    (hcarrier:∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t x=0):
    let Γ:=Scales.Gamma q L m
    let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ m)
    let F:=fun s=>HierarchyExteriorFiniteGradient.field q L N m strength (fun j i=>μ j i s)
    let I:=TransportMoment.centroid ω
    let b:=fun i=>center (μ m i t)
    let c:=SourceRigidResidual.mean b
    let H:=256*Scales.h L^Scales.beta q*Scales.R L m^(Scales.nu q-3)
    (∀i,Integrable (fun x:Plane=>μ m i t x • x) volume ∧
      Integrable (fun x:Plane=>μ m i t x • F t x) volume ∧
      Integrable (fun x:Plane=>μ m i t x*‖x-b i‖^2) volume) ∧
    HasDerivAt I (centroidRate ω F t) t ∧
    ‖deriv I t-fderiv ℝ (F t) c (I t)‖≤H*Γ*
      (‖GeneralPairs.d₁ b‖*(‖GeneralPairs.m₁ b-c‖+‖GeneralPairs.d₁ b‖)+
        ‖GeneralPairs.d₂ b‖*(‖GeneralPairs.m₂ b-c‖+‖GeneralPairs.d₂ b‖)+
        ∑i:Fin 4,variance (μ m i t)) :=by
  dsimp only
  let Γ:=Scales.Gamma q L m
  let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ m)
  let F:=fun s=>HierarchyExteriorFiniteGradient.field q L N m strength (fun j i=>μ j i s)
  let I:=TransportMoment.centroid ω
  let b:=fun i=>center (μ m i t)
  let c:=SourceRigidResidual.mean b
  let H:=256*Scales.h L^Scales.beta q*Scales.R L m^(Scales.nu q-3)
  let S:=Metric.closedBall (Z+(Scales.R L m:Plane)) (δ*Scales.R L m)
  let U:=Metric.ball (Z+(Scales.R L m:Plane)) (2*δ*Scales.R L m)
  have htC:t∈Icc (0:ℝ) T:=Ioo_subset_Icc_self ht
  have hNow1 (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (h1 j hj i) t htC).1
  have hNowTop (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (hTop j hj i) t htC).1
  have hProb (j:ℕ) (hj:j≤N) (i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t htC)
      (htr j hj i t htC) (memLp_one_iff_integrable.mp (h1 j hj i)) (hpos j hj i)
  have hMass (j:ℕ) (hj:j≤N) (i:Fin 4):(∫x:Plane,μ j i t x)=1:=
    (hProb j hj i).2.2.trans (hmass j hj i)
  have hCenters (i:Fin 4):=SourceProbabilityCentroidBall.centroid_mem_closedBall
    (hNow1 m hmN i) (hNowTop m hmN i) (hProb m hmN i).2.1
    (hMass m hmN i) (mul_pos hδ (Scales.R_pos L m)).le (hcarrier m hmN i)
  have hMean:c∈S:=NeutralClusterVelocityTaylor.mean_mem_closedBall b (fun i=>(hCenters i).2.2)
  have hSU:S⊆U:=Metric.closedBall_subset_ball (by
    have hh:=mul_pos hδ (Scales.R_pos L m)
    linarith only [hh])
  have hSmooth:ContDiffOn ℝ (⊤:ℕ∞) (F t) U:=
    (HierarchyExteriorSpatialRegularity.spatially_smooth (q:=q) hL hδ.le hδmax strength
      (fun j i=>μ j i t) Z (fun j hj i=>memLp_one_iff_integrable.mp (hNow1 j hj i)) hcarrier).1
  have hC2 (x:Plane) (hx:x∈S):ContDiffAt ℝ 2 (F t) x:=
    ((hSmooth x (hSU hx)).contDiffAt (Metric.isOpen_ball.mem_nhds (hSU hx))).of_le
      (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  have hAbs (i:Fin 4):|strength i|=1:=by fin_cases i <;> norm_num [strength]
  have hHess (x:Plane) (hx:x∈S):‖fderiv ℝ (fderiv ℝ (F t)) x‖≤H:=
    (HierarchyExteriorCoarseHessian.finite_field_hessian_bound hq hL hδ.le hδmax hmN strength hAbs
      (fun j i=>μ j i t) Z x (fun j hj i=>memLp_one_iff_integrable.mp (hNow1 j hj i))
      (fun j hj i=>(hProb j hj i).2.1) hMass hcarrier (hSU hx)).2.2
  have hStatic:=SourceGroupedImpulseRemainder.four_tag
    (convex_closedBall (Z+(Scales.R L m:Plane)) (δ*Scales.R L m)) hC2 hHess
    (hNowTop m hmN) (fun i=>(hProb m hmN i).2.1) (hMass m hmN)
    (mul_pos hδ (Scales.R_pos L m)).le (hcarrier m hmN) (Subset.rfl) hMean Γ
  obtain ⟨_,_,_,_,_,_,hJet,_⟩:=HierarchySignedImpulseDynamicsC1.at_index hT hmN hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hCS hμ
  have hD:HasDerivAt I (centroidRate ω F t) t:=hJet t ht
  refine ⟨hStatic.1,hD,?_⟩
  rw [hD.deriv]
  have hh:=hStatic.2.2.2.2.2
  rw [abs_of_pos (Scales.Gamma_pos q L m)] at hh
  exact hh

end EulerLean.Patch.HierarchyAllIndexImpulseRemainderC1
