import EulerLean.Patch.SourceNormalizationFrame
import EulerLean.Euler.RegularFlowStrongTransport

/-!
# Actual transported mean and literal source-defect normalization

Source PDF pp.23--24, (3.11)--(3.12). ONE original RLF/exact transport
and initial one/Top/compact data derive actual centroid and mean AC,
current Top membership and genuine common coarse carriers. The physical
external field is LITERALLY u minus the whole Gamma*epsilon cluster.
Only closed graph continuity of that actual exterior is required.

The component is EXACTLY density d 1 mu at the ORIGINAL physical time
tin+tau*s. Actual first moments identify its literal arithmetic mean.
Genuine prefix AC and AE chain rules derive the ACTUAL normalized mean
jet, before sourceRelativeVelocity and the finite sourceDefect are scaled.
There is ONE AE certificate before ALL component directions.

The same physical source defect is genuinely L1 from original transport,
actual mean AC and continuous point paths. Its prefix integrability is
transferred before AE identification with the actual normalized defect.
The resulting exact integral factor is 1/d; original time, phase, Omega
and original maps/data are retained. S=0 is included, with no endpoint
jet. Rotation derivative scaling is the separate frozen220 certificate.

No supplied current membership/carrier/centroid or mean AC/jet, desired
W law, normalized W measurability/integrability, numerical budget,
normalized transport oracle, Pe, joint time infinity or future geometry
is assumed. The actual physical velocity's finite uniform bound and
original field graph-continuity/separation are honest source data; no
smallness or simultaneous stopped finite-family construction is claimed.
-/

noncomputable section
namespace EulerLean.Patch.SourceMeanNormalizationC0
open Set Filter MeasureTheory Euler SourceNormalizationJetsC1 ClusterCorrectedTransport
open scoped ENNReal NNReal Topology

theorem source_data {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T d Γ τ S ell : ℝ} (hT : 0 < T) (hd : 0 < d) (hΓ : 0 < Γ) (hτ : τ=d^2/Γ)
    (hS : 0 ≤ S) {tin : ℝ} (htin : 0 ≤ tin) (hEnd : tin+τ*S ≤ T) (hell : 0 < ell)
    (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htr : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t-centers μ j t‖)
    {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 T) {D : ι → Set (ℝ × Plane)}
    (hV : ∀ i, ContinuousOn (Function.uncurry (ClusterVarianceDynamics.exteriorField (fun j => Γ*ε j) μ u)) (D i))
    (hgraph : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t,centers μ i t) ∈ D i) :
    let V := ClusterVarianceDynamics.exteriorField (fun j => Γ*ε j) μ u
    let ν := fun j s => CanonicalSpatialRescaling.density d 1 (μ j (time tin τ s))
    let cn := SourceMeanCenter.center ν
    let cp := SourceMeanCenter.center μ
    let Wp := fun t => (PrescribedExteriorTransport.sourceDefect (fun j => Γ*ε j) μ V cp (deriv cp) Ω t : ℝ)
    let Wn := fun s => (PrescribedExteriorTransport.sourceDefect ε ν (velocity tin τ d V) cn (deriv cn)
      (fun z => τ*Ω (time tin τ z)) s : ℝ)
    AbsolutelyContinuousOnInterval cn 0 S ∧
      (∀ s ∈ Icc (0 : ℝ) S, cn s=d⁻¹ • cp (time tin τ s)) ∧
      (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
        HasDerivAt cn ((τ/d) • deriv cp (time tin τ s)) s ∧
        (∀ i, PrescribedExteriorTransport.sourceRelativeVelocity ε ν (velocity tin τ d V) cn (deriv cn)
          (fun z => τ*Ω (time tin τ z)) s i =
          (τ/d) • PrescribedExteriorTransport.sourceRelativeVelocity (fun j => Γ*ε j) μ V cp (deriv cp) Ω (time tin τ s) i) ∧
        Wn s=(τ/d)*Wp (time tin τ s)) ∧
      Integrable Wn ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      (∫ s in 0..S,Wn s)=d⁻¹*(∫ t in tin..tin+τ*S,Wp t) := by
  have hτpos : 0 < τ := by rw [hτ]; positivity
  let V := ClusterVarianceDynamics.exteriorField (fun j => Γ*ε j) μ u
  let ν := fun j s => CanonicalSpatialRescaling.density d 1 (μ j (time tin τ s))
  let cn := SourceMeanCenter.center ν
  let cp := SourceMeanCenter.center μ
  let Wp := fun t => (PrescribedExteriorTransport.sourceDefect (fun j => Γ*ε j) μ V cp (deriv cp) Ω t : ℝ)
  let Wn := fun s => (PrescribedExteriorTransport.sourceDefect ε ν (velocity tin τ d V) cn (deriv cn)
    (fun z => τ*Ω (time tin τ z)) s : ℝ)
  obtain ⟨hb,hMean,hMeanC,hMeanI,hMeanD,hPoint,hWASM,hWI⟩ := SourceMeanCenterC0.transported_source_data
    (fun j => Γ*ε j) hT hell hflow htr h1 hc hμ hu hU hspeed hsep hΩ hV hgraph
  choose R hR hCar using fun i => IntervalCentroidTransport.coarse_support hT hflow (htr i) (hc i) hU hspeed
  have hCurrent (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : MemLp (μ i t) ⊤ volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i) (hTop i) t ht).1
  have hTime (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) : time tin τ s ∈ Icc (0 : ℝ) T := by
    dsimp only [time]
    exact ⟨add_nonneg htin (mul_nonneg hτpos.le hs.1),
      by linarith only [mul_le_mul_of_nonneg_left hs.2 hτpos.le,hEnd]⟩
  have hCarrier (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) (i : ι) : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) (R i) → μ i (time tin τ s) x=0 :=
    (hCar i (time tin τ s) (hTime s hs)).mono
      (fun x hx hn => hx (fun hin => hn (Metric.ball_subset_closedBall hin)))
  have hCenters (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) (i : ι) :
      centers ν i s=d⁻¹ • centers μ i (time tin τ s) :=
    (SourceProbabilityMoments.centroid hd (hCurrent _ (hTime s hs) i) (hCarrier s hs i)).2.2
  have hMeanEq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) : cn s=d⁻¹ • cp (time tin τ s) :=
    SourceNormalizationFrame.actual_mean hd tin τ μ s (fun _ => 0) R
      (fun i => hCurrent _ (hTime s hs) i) (hCarrier s hs)
  have hab : tin ≤ tin+τ*S := le_add_of_nonneg_right (mul_nonneg hτpos.le hS)
  have hSub : uIcc tin (tin+τ*S) ⊆ uIcc (0 : ℝ) T := by
    rw [uIcc_of_le hab,uIcc_of_le hT.le]
    exact Icc_subset_Icc htin hEnd
  have hMeanPrefix := hMean.mono hSub
  have hShift : AbsolutelyContinuousOnInterval (fun z => cp (tin+z)) 0 (τ*S) := by
    apply Flow.RestartedIntervalFlow.absolutelyContinuous_precomp_add
    simpa only [add_zero] using hMeanPrefix
  have hPrecomp := ACTimeScaling.precomp_positive_mul (f := fun z => cp (tin+z)) (a := 0) (b := S) hτpos
    (by simpa only [mul_zero] using hShift)
  have hNormAC : AbsolutelyContinuousOnInterval cn 0 S :=
    TransportMoment.absolutelyContinuousOnInterval_congr (hPrecomp.const_smul d⁻¹) (by
      intro s hs
      exact (hMeanEq s (by simpa only [uIcc_of_le hS] using hs)).symm)
  have hPhysical : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo tin (tin+τ*S))),
      HasDerivAt cp (deriv cp t) t := by
    filter_upwards [hMeanPrefix.boundedVariationOn.ae_differentiableAt_of_mem_uIcc.filter_mono
      (ae_mono Measure.restrict_le_self),ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact (ht (by simpa only [uIcc_of_le hab] using Ioo_subset_Icc_self htm)).hasDerivAt
  have hD : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
      HasDerivAt cn ((τ/d) • deriv cp (time tin τ s)) s := by
    filter_upwards [SourceNormalizationFrame.ae_time hτpos hPhysical,ae_restrict_mem measurableSet_Ioo] with s hs hsm
    have hh := (hs.scomp s (((hasDerivAt_id s).const_mul τ).const_add tin)).const_smul d⁻¹
    have hdScaled : HasDerivAt (fun z => d⁻¹ • cp (time tin τ z)) ((τ/d) • deriv cp (time tin τ s)) s := by
      simpa only [Function.comp_def,time,smul_smul,mul_one,div_eq_mul_inv,mul_comm] using! hh
    apply hdScaled.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hsm.1 hsm.2] with z hz
    exact hMeanEq z hz
  have hAll : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
      HasDerivAt cn ((τ/d) • deriv cp (time tin τ s)) s ∧
      (∀ i, PrescribedExteriorTransport.sourceRelativeVelocity ε ν (velocity tin τ d V) cn (deriv cn)
        (fun z => τ*Ω (time tin τ z)) s i =
        (τ/d) • PrescribedExteriorTransport.sourceRelativeVelocity (fun j => Γ*ε j) μ V cp (deriv cp) Ω (time tin τ s) i) ∧
      Wn s=(τ/d)*Wp (time tin τ s) := by
    filter_upwards [hD,ae_restrict_mem measurableSet_Ioo] with s hs hsm
    have hsC := Ioo_subset_Icc_self hsm
    refine ⟨hs,?_,?_⟩
    · intro i
      have hh := SourceNormalizationFrame.sourceRelativeVelocity hd hΓ hτ tin ε μ ν V cp (deriv cp) Ω s i (hCenters s hsC)
      simpa only [PrescribedExteriorTransport.sourceRelativeVelocity,hMeanEq s hsC,hs.deriv] using hh
    · have hh := SourceNormalizationFrame.actual_sourceDefect hd hΓ hτ tin ε μ V (deriv cp) Ω s
        (fun _ => 0) R (fun i => hCurrent _ (hTime s hsC) i) (hCarrier s hsC)
      dsimp only [Wn,Wp]
      simpa only [PrescribedExteriorTransport.sourceDefect,PrescribedExteriorTransport.sourceRelativeVelocity,hs.deriv] using hh
  have hEq : Wn =ᵐ[(volume : Measure ℝ).restrict (Icc 0 S)] (fun s => (τ/d)*Wp (time tin τ s)) := by
    have hh := hAll.mono (fun s hs => hs.2.2)
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  have hPhysicalI : IntervalIntegrable Wp volume tin (tin+τ*S) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hWI).mono_set hSub
  have hScaled := SourceNormalizationFrame.weighted_integral hτpos tin S (τ/d) hPhysicalI
  have hNormI : Integrable Wn ((volume : Measure ℝ).restrict (Icc 0 S)) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp hScaled.1).congr hEq.symm
  refine ⟨hNormAC,hMeanEq,hAll,hNormI,?_⟩
  have hEqO : Wn =ᵐ[(volume : Measure ℝ).restrict (uIoc 0 S)] (fun s => (τ/d)*Wp (time tin τ s)) := by
    rw [uIoc_of_le hS]
    exact hEq.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
  rw [intervalIntegral.integral_congr_ae_restrict hEqO,hScaled.2]
  congr 1
  field_simp [hτpos.ne']

end EulerLean.Patch.SourceMeanNormalizationC0
