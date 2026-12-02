import EulerLean.Patch.CanonicalCentroidC1
import EulerLean.Patch.SourceProbabilityMoments
import EulerLean.Patch.SourceNormalizationFrame

/-!
# True normalized density centroid jets from original canonical transport

Source PDF pp.23--24,32--35. SAME canonical-total/tag RLF and exact
transport, initial L1/Top/compact data and joint tag measurability derive
physical centroid AC and interior C1. Actual canonical finite speed gives
a genuine coarse carrier. Transported Top and that carrier give BOTH
physical and normalized first-moment integrability BEFORE identifying
the ACTUAL normalized centroid on the closed prefix.

Positive affine composition and local equality then give genuine AC,
interior C1 and TRUE HasDerivAt at EVERY interior normalized time, with
factor tau/d times the ORIGINAL canonical velocity average. No desired
centroid ODE/jet, current carrier/norm/center, velocity bound, geometry,
normalized transport or rate continuity is assumed. No endpoint jet is
assigned; S=0 is covered. Arbitrary positive tau is legitimate for this
coordinate identity; source applications retain the original d^2/Gamma.
This supplies no quantitative point-vortex approximation or action bound.
-/

noncomputable section
namespace EulerLean.Patch.SourceNormalizedCentroidC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem source_data {T d τ S : ℝ} (hT : 0 < T) (hd : 0 < d) (hτ : 0 < τ)
    (hS : 0 ≤ S) {tin : ℝ} (htin : 0 ≤ tin) (hEnd : tin+τ*S ≤ T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) :
    let ν := fun s => CanonicalSpatialRescaling.density d 1 (μ (time tin τ s))
    AbsolutelyContinuousOnInterval (centroid ν) 0 S ∧
      ContDiffOn ℝ 1 (centroid ν) (Ioo 0 S) ∧
      (∀ s ∈ Icc (0 : ℝ) S,
        Integrable (fun x : Plane => μ (time tin τ s) x • x) volume ∧
        Integrable (fun y : Plane => ν s y • y) volume ∧
        centroid ν s=d⁻¹ • centroid μ (time tin τ s)) ∧
      ∀ s ∈ Ioo (0 : ℝ) S, HasDerivAt (centroid ν)
        ((τ/d) • centroidRate μ (fun t => canonicalVelocity (Ω t)) (time tin τ s)) s := by
  dsimp only
  let ν := fun s => CanonicalSpatialRescaling.density d 1 (μ (time tin τ s))
  have hPhysical := CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop htr
    (memLp_one_iff_integrable.mp h1) hc hμ
  have hField := TransportedClusterCanonicalRegularity.source_field_inputs (ι := Unit) hT.le
    (fun _ => (1 : ℝ)) (μ := fun _ => Ω) (μ₀ := fun _ => Ω₀) hflow
    (fun _ => hΩtr) (fun _ => hΩ1) (fun _ => hΩTop)
  have he : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => Ω)=Ω := by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [he] at hField
  obtain ⟨_,U,hU,_,_,_,_,_,hspeed,_⟩ := hField
  obtain ⟨R,hR,hCarrier⟩ := IntervalCentroidTransport.coarse_support hT hflow htr hc hU hspeed
  have hTime (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) : time tin τ s ∈ Icc (0 : ℝ) T := by
    dsimp only [time]
    exact ⟨add_nonneg htin (mul_nonneg hτ.le hs.1),
      by linarith only [mul_le_mul_of_nonneg_left hs.2 hτ.le,hEnd]⟩
  have hOpenTime (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) S) : time tin τ s ∈ Ioo (0 : ℝ) T := by
    have hl := mul_pos hτ hs.1
    have hu := mul_lt_mul_of_pos_left hs.2 hτ
    constructor <;> dsimp only [time] <;> linarith only [hl,hu,htin,hEnd]
  have hMoments (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) :
      Integrable (fun x : Plane => μ (time tin τ s) x • x) volume ∧
      Integrable (fun y : Plane => ν s y • y) volume ∧
      centroid ν s=d⁻¹ • centroid μ (time tin τ s) := by
    have hCurrent := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htr hTop _ (hTime s hs)).1
    have hsupp : ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (0 : Plane) R → μ (time tin τ s) x=0 :=
      (hCarrier _ (hTime s hs)).mono (fun x hx hn => hx (fun hin => hn (Metric.ball_subset_closedBall hin)))
    exact SourceProbabilityMoments.centroid hd hCurrent hsupp
  have hab : tin ≤ tin+τ*S := le_add_of_nonneg_right (mul_nonneg hτ.le hS)
  have hPrefix := hPhysical.2.1.mono (show uIcc tin (tin+τ*S) ⊆ uIcc (0 : ℝ) T by
    rw [uIcc_of_le hab,uIcc_of_le hT.le]
    exact Icc_subset_Icc htin hEnd)
  have hShift : AbsolutelyContinuousOnInterval (fun u => centroid μ (tin+u)) 0 (τ*S) := by
    apply Flow.RestartedIntervalFlow.absolutelyContinuous_precomp_add
    simpa only [add_zero] using hPrefix
  have hPrecomp := ACTimeScaling.precomp_positive_mul (f := fun u => centroid μ (tin+u))
    (a := 0) (b := S) hτ (by simpa only [mul_zero] using hShift)
  have hAC : AbsolutelyContinuousOnInterval (centroid ν) 0 S :=
    TransportMoment.absolutelyContinuousOnInterval_congr (hPrecomp.const_smul d⁻¹) (by
      intro s hs
      exact (hMoments s (by simpa only [uIcc_of_le hS] using hs)).2.2.symm)
  have hTimeC1 : ContDiff ℝ 1 (time tin τ) := by unfold time; fun_prop
  have hC1 : ContDiffOn ℝ 1 (centroid ν) (Ioo 0 S) := by
    apply ((hPhysical.2.2.2.2.comp hTimeC1.contDiffOn hOpenTime).const_smul d⁻¹).congr
    intro s hs
    exact (hMoments s (Ioo_subset_Icc_self hs)).2.2
  refine ⟨hAC,hC1,hMoments,?_⟩
  intro s hs
  have hD := hPhysical.2.2.2.1 (time tin τ s) (hOpenTime s hs)
  have hh := (hD.scomp s (((hasDerivAt_id s).const_mul τ).const_add tin)).const_smul d⁻¹
  have hScaled : HasDerivAt (fun u => d⁻¹ • centroid μ (time tin τ u))
      ((τ/d) • centroidRate μ (fun t => canonicalVelocity (Ω t)) (time tin τ s)) s := by
    simpa only [Function.comp_def,time,smul_smul,mul_one,div_eq_mul_inv,mul_comm] using! hh
  apply hScaled.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with z hz
  exact (hMoments z hz).2.2

end EulerLean.Patch.SourceNormalizedCentroidC1
