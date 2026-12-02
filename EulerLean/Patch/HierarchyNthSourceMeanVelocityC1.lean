import EulerLean.Patch.HierarchyNthSourceVelocityClock
import EulerLean.Patch.HierarchyAlignedSourceQuantitiesC1
import EulerLean.Patch.SourceProbabilityCentroidBall
import EulerLean.Patch.NeutralClusterVelocityTaylor
import EulerLean.Euler.ActiveTransportTransfer

/-!
# Actual nth-source velocity at the unsigned observing means

Source printed51, the fine SOURCE term C_kn in(5.16). Original two-history
transport gives actual current probabilities and BOTH first integrabilities
before centroid/mean localization and normalized-position identification.
The larger-index unsigned means lie in the genuine receiving macroballs.
Their exact aligned displacement has NO receiver shape term. The original
nth-source clock row then retains BOTH physical variance sums, no graph
at n, current variance cap, new scale, phase or relative envelope.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNthSourceMeanVelocityC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic
open HierarchyNthSourceGradientClock HierarchyAlignedPositions Vortex
open scoped ENNReal Topology

theorem at_time {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64)
    {k n:ℕ} (hkn:k<n) {N:Fin 2→ℕ} (hnN:∀h,n≤N h)
    {H:Fin 2→ℝ} {Ω:Fin 2→ℝ→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h)
      (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h m,m≤N h→∀i,Flow.ExactTransportOn (H h) (μ h m i) (μ₀ h m i) (X h))
    (h1:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) 1 volume)
    (hTop:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) ⊤ volume)
    (hpos:∀h m,m≤N h→∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ h m i y)
    (hmass:∀h m,m≤N h→∀i,(∫y:Plane,μ₀ h m i y)=1)
    (t:ℝ) (ht:∀h,t∈Icc (0:ℝ) (H h)) (Z:Fin 2→Plane)
    (hcarrier:∀h m,m≤N h→∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)→μ h m i t y=0):
    let b:=HierarchyAlignedSourceQuantitiesC1.configuration μ t
    let c:=fun h m=>SourceRigidResidual.mean (b h m)
    let ρ:=fun h i=>μ h n i t
    let Δy:=fun i=>normalizedPosition q L b 0 n i-normalizedPosition q L b 1 n i
    let P:=positionDifference L k (ρ 0) (ρ 1) (c 0 k) (c 1 k)
    let Q:=shapeDifference q L n (ρ 0) (ρ 1)
    let V:=varianceFactor q L n (ρ 0) (ρ 1)
    (∀h m,m≤N h→∀i,MemLp (μ h m i t) 1 volume ∧ MemLp (μ h m i t) ⊤ volume ∧
      (∀ᵐy∂(volume:Measure Plane),0≤μ h m i t y) ∧ (∫y:Plane,μ h m i t y)=1 ∧
      Integrable (fun x:Plane=>μ h m i t x • x) volume ∧
      Integrable (fun y:Plane=>CanonicalSpatialRescaling.density (Scales.d q L m) 1 (μ h m i t) y • y) volume ∧
      CorrectedEnergyStatic.center (CanonicalSpatialRescaling.density (Scales.d q L m) 1 (μ h m i t))=
        (Scales.d q L m)⁻¹ • b h m i ∧
      b h m i∈Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)) ∧
    (∀h m,m≤N h→c h m∈Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)) ∧
    P=‖alignedCenterDifference L b n k‖ ∧ Q=∑i:Fin 4,‖Δy i‖ ∧
    HierarchyNthSourceJetComparison.Comparison q L n k (ρ 0) (ρ 1) (c 0 k) (c 1 k) ∧
    (Scales.tau q L n/Scales.R L k)*
      ‖HierarchyVelocitySplitting.configuration q L ConfigurationField.strength (fun m i=>μ 0 m i t) n (c 0 k)-
        HierarchyVelocitySplitting.configuration q L ConfigurationField.strength (fun m i=>μ 1 m i t) n (c 1 k)‖≤
      64*Scales.tau q L n*Scales.h L^Scales.beta q*‖alignedCenterDifference L b n k‖+
      4*Scales.positionRatio q L n^3*(∑i:Fin 4,‖Δy i‖)+128*Scales.eta q L n^2*V:=by
  dsimp only
  let b:=HierarchyAlignedSourceQuantitiesC1.configuration μ t
  let c:=fun h m=>SourceRigidResidual.mean (b h m)
  let ρ:=fun h i=>μ h n i t
  have hkN (h:Fin 2):k≤N h:=hkn.le.trans (hnN h)
  have hcur1 (h:Fin 2) (m:ℕ) (hm:m≤N h) (i:Fin 4):MemLp (μ h m i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at
      (hflow h) (htr h m hm i) (h1 h m hm i) t (ht h)).1
  have hcurTop (h:Fin 2) (m:ℕ) (hm:m≤N h) (i:Fin 4):MemLp (μ h m i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at
      (hflow h) (htr h m hm i) (hTop h m hm i) t (ht h)).1
  have hProb (h:Fin 2) (m:ℕ) (hm:m≤N h) (i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport
      ((hflow h).inverse_at t (ht h)) (htr h m hm i t (ht h))
      (memLp_one_iff_integrable.mp (h1 h m hm i)) (hpos h m hm i)
  have hMass (h:Fin 2) (m:ℕ) (hm:m≤N h) (i:Fin 4):
      (∫y:Plane,μ h m i t y)=1:=(hProb h m hm i).2.2.trans (hmass h m hm i)
  have hQuant:=HierarchyAlignedSourceQuantitiesC1.at_time q L δ N k n 0 hkN hnN hflow μ μ₀ htr hTop t ht Z hcarrier
  have hCenter (h:Fin 2) (m:ℕ) (hm:m≤N h) (i:Fin 4):=
    SourceProbabilityCentroidBall.centroid_mem_closedBall (hcur1 h m hm i) (hcurTop h m hm i)
      (hProb h m hm i).2.1 (hMass h m hm i)
      (mul_nonneg hδ.le (Scales.R_pos L m).le) (hcarrier h m hm i)
  have hMean (h:Fin 2) (m:ℕ) (hm:m≤N h):
      c h m∈Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m):=
    NeutralClusterVelocityTaylor.mean_mem_closedBall (b h m) (fun i=>(hCenter h m hm i).2.2)
  have hMeanN (h:Fin 2):HierarchyNthSourceGradientClock.mean (ρ h)=c h n:=by
    simp only [HierarchyNthSourceGradientClock.mean,c,b,HierarchyAlignedSourceQuantitiesC1.configuration,
      ρ,SourceRigidResidual.mean,Vortex.centroid,Fin.sum_univ_four,Complex.real_smul,
      Complex.ofReal_inv,Complex.ofReal_ofNat]
    exact inv_mul_eq_div _ _
  have hP:positionDifference L k (ρ 0) (ρ 1) (c 0 k) (c 1 k)=‖alignedCenterDifference L b n k‖:=by
    dsimp only [positionDifference]
    rw [hMeanN 0,hMeanN 1,sub_sub_sub_comm]
    change ‖centerDifference b k-centerDifference b n‖/Scales.R L k=
      ‖(Scales.R L k)⁻¹ • (centerDifference b k-centerDifference b n)‖
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Scales.R_pos L k).le),inv_mul_eq_div]
  have hx (h:Fin 2):c h k∈Metric.closedBall (Z h+(Scales.R L k:Plane)) (2*δ*Scales.R L k):=by
    apply Metric.closedBall_subset_closedBall _ (hMean h k (hkN h))
    have hh:=mul_nonneg hδ.le (Scales.R_pos L k).le
    simpa only [two_mul,mul_add,add_mul] using le_add_of_nonneg_right hh
  have hVelocity:=HierarchyNthSourceVelocityClock.at_time hq hL hScale hδ hδmax hkn hflow
    (fun h i=>μ h n i) (fun h i=>μ₀ h n i) (fun h i=>htr h n (hnN h) i)
    (fun h i=>h1 h n (hnN h) i) (fun h i=>hTop h n (hnN h) i)
    (fun h i=>hpos h n (hnN h) i) (fun h i=>hmass h n (hnN h) i)
    t ht Z (fun h=>c h k) (fun h i=>hcarrier h n (hnN h) i) hx
  refine ⟨fun h m hm i=>⟨hcur1 h m hm i,hcurTop h m hm i,(hProb h m hm i).2.1,
    hMass h m hm i,(hQuant.1 h m hm i).1,(hQuant.1 h m hm i).2.1,
    (hQuant.1 h m hm i).2.2,(hCenter h m hm i).2.2⟩,hMean,hP,hQuant.2.1,hVelocity.1,?_⟩
  dsimp only [ρ] at hP
  simpa only [hP,hQuant.2.1] using! hVelocity.2

end EulerLean.Patch.HierarchyNthSourceMeanVelocityC1
