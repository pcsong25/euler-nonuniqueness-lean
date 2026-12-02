import EulerLean.Patch.HierarchyExteriorSpatialRegularity
import EulerLean.Patch.HierarchySourceMeanBallGapC1

/-!
# Actual remote finite-patch observing correction at the distinguished index

Source printed51: the observing PATCH correction at index n is bounded
absolutely by the actual remote Hessian times the actual variances.
Original transport supplies current probabilities and genuine first
moments before the centroids, spatial Hessian and unsigned averaging.
No chart, incoming variance bound or temporal jet is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyRemoteObserverAverageC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex
open scoped ENNReal Topology

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

/-- The whole remote field excludes the receiving INDEX, with all other tags retained. -/
theorem at_time {q L δ T:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hδ:0<δ) (hδmax:δ≤1/64) {n N:ℕ} (hnN:n+1≤N)
    (ε:Fin 4→ℝ) (hε:∀i,|ε i|=1)
    {Ω:ℝ→Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun s=>canonicalVelocity (Ω s)) X Y)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀m≤N,∀i,Flow.ExactTransportOn T (μ m i) (μ₀ m i) X)
    (h1:∀m≤N,∀i,MemLp (μ₀ m i) 1 volume)
    (hTop:∀m≤N,∀i,MemLp (μ₀ m i) ⊤ volume)
    (hpos:∀m≤N,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ m i x)
    (hmass:∀m≤N,∀i,(∫x:Plane,μ₀ m i x)=1)
    (t:ℝ) (ht:t∈Icc (0:ℝ) T) (Z:Plane)
    (hcarrier:∀m≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z+(Scales.R L m:Plane)) (δ*Scales.R L m)→μ m i t x=0):
    let F:=HierarchyExteriorFiniteGradient.field q L N (n+1) ε (fun m i=>μ m i t)
    let b:=fun i=>center (μ (n+1) i t)
    let H:=256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
    (∀i,Integrable (fun x:Plane=>μ (n+1) i t x • x) volume ∧
      Integrable (fun x:Plane=>μ (n+1) i t x • F x) volume ∧
      Integrable (fun x:Plane=>μ (n+1) i t x*‖x-b i‖^2) volume) ∧
    ‖SourceRigidResidual.mean (fun i=>∫x:Plane,μ (n+1) i t x • F x)-
      SourceRigidResidual.mean (fun i=>F (b i))‖≤H*(∑i:Fin 4,variance (μ (n+1) i t))/4:=by
  dsimp only
  classical
  let F:=HierarchyExteriorFiniteGradient.field q L N (n+1) ε (fun m i=>μ m i t)
  let b:=fun i=>center (μ (n+1) i t)
  let H:=256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
  let S:=Metric.closedBall (Z+(Scales.R L (n+1):Plane)) (δ*Scales.R L (n+1))
  let U:=Metric.ball (Z+(Scales.R L (n+1):Plane)) (2*δ*Scales.R L (n+1))
  have hNow1 (m:ℕ) (hm:m≤N) (i:Fin 4):MemLp (μ m i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr m hm i) (h1 m hm i) t ht).1
  have hNowTop (m:ℕ) (hm:m≤N) (i:Fin 4):MemLp (μ m i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr m hm i) (hTop m hm i) t ht).1
  have hProb (m:ℕ) (hm:m≤N) (i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr m hm i t ht) (memLp_one_iff_integrable.mp (h1 m hm i)) (hpos m hm i)
  have hNowMass (m:ℕ) (hm:m≤N) (i:Fin 4):(∫x:Plane,μ m i t x)=1:=
    (hProb m hm i).2.2.trans (hmass m hm i)
  have hCenters (i:Fin 4):=
    SourceProbabilityCentroidBall.centroid_mem_closedBall (hNow1 (n+1) hnN i) (hNowTop (n+1) hnN i)
      (hProb (n+1) hnN i).2.1 (hNowMass (n+1) hnN i)
      (mul_pos hδ (Scales.R_pos L (n+1))).le (hcarrier (n+1) hnN i)
  have hSU:S⊆U:=Metric.closedBall_subset_ball (by
    have hh:=mul_pos hδ (Scales.R_pos L (n+1))
    linarith only [hh])
  have hSmooth:ContDiffOn ℝ (⊤:ℕ∞) F U:=
    (HierarchyExteriorSpatialRegularity.spatially_smooth (q:=q) hL hδ.le hδmax ε
      (fun m i=>μ m i t) Z (fun m hm i=>memLp_one_iff_integrable.mp (hNow1 m hm i)) hcarrier).1
  have hC2 (x:Plane) (hx:x∈S):ContDiffAt ℝ 2 F x:=
    ((hSmooth x (hSU hx)).contDiffAt (Metric.isOpen_ball.mem_nhds (hSU hx))).of_le
      (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  have hHess (x:Plane) (hx:x∈S):‖fderiv ℝ (fderiv ℝ F) x‖≤H:=
    (HierarchyExteriorHessian.finite_field_hessian_bound hq hL hδ.le hδmax hnN ε hε
      (fun m i=>μ m i t) Z x (fun m hm i=>memLp_one_iff_integrable.mp (hNow1 m hm i))
      (fun m hm i=>(hProb m hm i).2.1) hNowMass hcarrier (hSU hx)).2.2
  have hAverage (i:Fin 4):=
    NeutralClusterVelocityTaylor.average_remainder_bound
      (convex_closedBall (Z+(Scales.R L (n+1):Plane)) (δ*Scales.R L (n+1))) hC2 hHess
      (hNowTop (n+1) hnN i) (hProb (n+1) hnN i).2.1 (hNowMass (n+1) hnN i)
      (hcarrier (n+1) hnN i) (Subset.rfl) (hCenters i).2.2
  have hEach (i:Fin 4):‖(∫x:Plane,μ (n+1) i t x • F x)-F (b i)‖≤H*variance (μ (n+1) i t):=by
    simpa only [b,CorrectedEnergyStatic.center,sub_self,map_zero,sub_zero,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero]
      using (hAverage i).2.2.2.2
  refine ⟨fun i=>⟨(hCenters i).1,(hAverage i).1,(hAverage i).2.1⟩,?_⟩
  have he:SourceRigidResidual.mean (fun i=>∫x:Plane,μ (n+1) i t x • F x)-
      SourceRigidResidual.mean (fun i=>F (b i))=
      (∑i:Fin 4,((∫x:Plane,μ (n+1) i t x • F x)-F (b i)))/4:=by
    simp only [SourceRigidResidual.mean,Vortex.centroid,Fin.sum_univ_four]
    ring
  rw [he,norm_div]
  norm_num only [Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
    ((Finset.sum_le_sum (fun i _=>hEach i)).trans_eq (Finset.mul_sum _ _ _).symm)) (by norm_num)

end EulerLean.Patch.HierarchyRemoteObserverAverageC1
