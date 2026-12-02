import EulerLean.Patch.SourceNormalizationJetsC1
import EulerLean.Patch.SourceMeanCenterC0
import EulerLean.Patch.SourceProbabilityMoments
import EulerLean.Euler.RestartedIntervalFlow
import Mathlib.Algebra.Order.Ring.Finset

/-!
# Genuine source mean-frame, finite defect and rotation normalization

Source PDF pp.23--24, (3.11)--(3.12). The original map remains
x=d*y, t=tin+tau*s and tau=d^2/Gamma, with NO moving translation or
reference-velocity subtraction. Physical Gamma*epsilon point strengths
become epsilon before the actual relative-frame finite sum is compared.

Arithmetic means and actual compact-density first moments identify the
literal normalized center. Fixed real perpendicular linearity gives
relative velocity factor tau/d, hence the SAME finite source maximum
has that factor. The generic frame a is explicitly a path; no theorem
here silently identifies it with a derivative of the normalized mean.
The actual density mean/defect clauses derive genuine weighted rows and
centroid scaling from finite carriers and MemLp infinity, rather than
assuming the desired center equality.

Actual positive affine time nonsingularity transfers ONE AE property.
Genuine integrability precedes the exact weighted prefix substitution.
For an ACTUAL AC physical rotation, translated/scaled AC and genuine AE
chain rules yield Omega_n'=tau^2*Omega_phys', true derivative-norm L1,
and its exact prefix integral factor tau. Endpoints are never assigned
jets, and zero normalized duration is covered. No numerical smallness,
Euler/transport/mean ODE, future geometry, time infinity or new phase is
assumed. A source-flow mean-derivative application is separate.
-/

noncomputable section
namespace EulerLean.Patch.SourceNormalizationFrame
open Set Filter MeasureTheory Euler SourceNormalizationJetsC1
open scoped ENNReal NNReal Topology

theorem mean_centers {ι : Type*} [Fintype ι] (tin τ d : ℝ) (b : ι → ℝ → Plane) (s : ℝ) :
    SourceMeanCenter.mean (SourceNormalizationJetsC1.centers tin τ d b) s =
      d⁻¹ • SourceMeanCenter.mean b (time tin τ s) := by
  simp only [SourceMeanCenter.mean,SourceNormalizationJetsC1.centers,←Finset.smul_sum,smul_smul]
  rw [mul_comm]

theorem relativeVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d Γ τ : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) (hτ : τ=d^2/Γ)
    (tin : ℝ) (ε : ι → ℝ) (b : ι → ℝ → Plane) (V : ℝ → Plane → Plane)
    (c a : ℝ → Plane) (Ω : ℝ → ℝ) (s : ℝ) (i : ι) :
    PrescribedExteriorTransport.sourcePointVelocity ε (SourceNormalizationJetsC1.centers tin τ d b)
      (velocity tin τ d V) s i - (τ/d) • a (time tin τ s) -
      (τ*Ω (time tin τ s)) • perp (SourceNormalizationJetsC1.centers tin τ d b i s-d⁻¹ • c (time tin τ s)) =
    (τ/d) • (PrescribedExteriorTransport.sourcePointVelocity (fun j => Γ*ε j) b V (time tin τ s) i -
      a (time tin τ s) - Ω (time tin τ s) • perp (b i (time tin τ s)-c (time tin τ s))) := by
  rw [SourceNormalizationJetsC1.sourcePointVelocity hd hΓ hτ]
  have hCenter : SourceNormalizationJetsC1.centers tin τ d b i s-d⁻¹ • c (time tin τ s) =
      d⁻¹ • (b i (time tin τ s)-c (time tin τ s)) := by
    simp only [SourceNormalizationJetsC1.centers,smul_sub]
  rw [hCenter,AdaptedRadius.perp_smul]
  simp only [smul_sub,smul_smul]
  congr 1
  rw [div_eq_mul_inv]
  congr 1
  ring

theorem sourceRelativeVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d Γ τ : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) (hτ : τ=d^2/Γ)
    (tin : ℝ) (ε : ι → ℝ) (μ ν : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane)
    (c a : ℝ → Plane) (Ω : ℝ → ℝ) (s : ℝ) (i : ι)
    (hcenters : ∀ j, ClusterCorrectedTransport.centers ν j s =
      d⁻¹ • ClusterCorrectedTransport.centers μ j (time tin τ s)) :
    PrescribedExteriorTransport.sourceRelativeVelocity ε ν (velocity tin τ d V)
      (fun u => d⁻¹ • c (time tin τ u)) (fun u => (τ/d) • a (time tin τ u))
      (fun u => τ*Ω (time tin τ u)) s i =
      (τ/d) • PrescribedExteriorTransport.sourceRelativeVelocity (fun j => Γ*ε j) μ V c a Ω (time tin τ s) i := by
  unfold PrescribedExteriorTransport.sourceRelativeVelocity PrescribedExteriorTransport.sourcePointVelocity
  simp_rw [hcenters]
  exact relativeVelocity hd hΓ hτ tin ε (ClusterCorrectedTransport.centers μ) V c a Ω s i

theorem sourceDefect {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d Γ τ : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) (hτ : τ=d^2/Γ)
    (tin : ℝ) (ε : ι → ℝ) (μ ν : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane)
    (c a : ℝ → Plane) (Ω : ℝ → ℝ) (s : ℝ)
    (hcenters : ∀ j, ClusterCorrectedTransport.centers ν j s =
      d⁻¹ • ClusterCorrectedTransport.centers μ j (time tin τ s)) :
    (PrescribedExteriorTransport.sourceDefect ε ν (velocity tin τ d V)
      (fun u => d⁻¹ • c (time tin τ u)) (fun u => (τ/d) • a (time tin τ u))
      (fun u => τ*Ω (time tin τ u)) s : ℝ) =
      (τ/d) * (PrescribedExteriorTransport.sourceDefect (fun j => Γ*ε j) μ V c a Ω (time tin τ s) : ℝ) := by
  have hpos : 0 ≤ τ/d := by rw [hτ]; positivity
  have hN (z : Plane) : ‖(τ/d) • z‖₊ = Real.toNNReal (τ/d)*‖z‖₊ := by
    apply NNReal.eq
    simp only [coe_nnnorm,NNReal.coe_mul,Real.coe_toNNReal _ hpos,norm_smul,Real.norm_of_nonneg hpos]
  unfold PrescribedExteriorTransport.sourceDefect
  simp_rw [sourceRelativeVelocity hd hΓ hτ tin ε μ ν V c a Ω s _ hcenters,hN]
  rw [←Finset.mul_sup₀,NNReal.coe_mul,Real.coe_toNNReal _ hpos]

theorem actual_mean {ι : Type*} [Fintype ι] {d : ℝ} (hd : 0 < d)
    (tin τ : ℝ) (μ : ι → ℝ → Plane → ℝ) (s : ℝ) (b : ι → Plane) (R : ι → ℝ)
    (hTop : ∀ j, MemLp (μ j (time tin τ s)) ⊤ volume)
    (hs : ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (b j) (R j) → μ j (time tin τ s) x=0) :
    SourceMeanCenter.center (fun j u => CanonicalSpatialRescaling.density d 1 (μ j (time tin τ u))) s =
      d⁻¹ • SourceMeanCenter.center μ (time tin τ s) := by
  have hCenters (j : ι) : ClusterCorrectedTransport.centers
      (fun j u => CanonicalSpatialRescaling.density d 1 (μ j (time tin τ u))) j s =
      d⁻¹ • ClusterCorrectedTransport.centers μ j (time tin τ s) :=
    (SourceProbabilityMoments.centroid hd (hTop j) (hs j)).2.2
  simp only [SourceMeanCenter.center,SourceMeanCenter.mean]
  simp_rw [hCenters]
  rw [←Finset.smul_sum,smul_smul,smul_smul,mul_comm]

theorem actual_sourceDefect {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d Γ τ : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) (hτ : τ=d^2/Γ)
    (tin : ℝ) (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane)
    (a : ℝ → Plane) (Ω : ℝ → ℝ) (s : ℝ) (b : ι → Plane) (R : ι → ℝ)
    (hTop : ∀ j, MemLp (μ j (time tin τ s)) ⊤ volume)
    (hs : ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (b j) (R j) → μ j (time tin τ s) x=0) :
    (PrescribedExteriorTransport.sourceDefect ε
      (fun j u => CanonicalSpatialRescaling.density d 1 (μ j (time tin τ u))) (velocity tin τ d V)
      (SourceMeanCenter.center (fun j u => CanonicalSpatialRescaling.density d 1 (μ j (time tin τ u))))
      (fun u => (τ/d) • a (time tin τ u)) (fun u => τ*Ω (time tin τ u)) s : ℝ) =
      (τ/d) * (PrescribedExteriorTransport.sourceDefect (fun j => Γ*ε j) μ V
        (SourceMeanCenter.center μ) a Ω (time tin τ s) : ℝ) := by
  have hCenters (j : ι) : ClusterCorrectedTransport.centers
      (fun j u => CanonicalSpatialRescaling.density d 1 (μ j (time tin τ u))) j s =
      d⁻¹ • ClusterCorrectedTransport.centers μ j (time tin τ s) :=
    (SourceProbabilityMoments.centroid hd (hTop j) (hs j)).2.2
  have hMean := actual_mean hd tin τ μ s b R hTop hs
  unfold PrescribedExteriorTransport.sourceDefect PrescribedExteriorTransport.sourceRelativeVelocity
  rw [hMean]
  exact sourceDefect hd hΓ hτ tin ε μ _ V (SourceMeanCenter.center μ) a Ω s hCenters

theorem ae_time {τ tin S : ℝ} (hτ : 0 < τ) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo tin (tin+τ*S))), P t) :
    ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), P (time tin τ s) := by
  have hFull := (measurePreserving_add_left (volume : Measure ℝ) tin).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hτ.ne')
  have hRestricted := hFull.restrict (s := Ioo 0 S) (t := Ioo tin (tin+τ*S)) (by
    intro s hs
    change tin+τ*s ∈ Ioo tin (tin+τ*S)
    exact ⟨lt_add_of_pos_right tin (mul_pos hτ hs.1),by linarith only [mul_lt_mul_of_pos_left hs.2 hτ]⟩)
  exact hRestricted.ae hP

theorem weighted_integral {τ : ℝ} (hτ : 0 < τ) (tin S c : ℝ) {f : ℝ → ℝ}
    (hI : IntervalIntegrable f volume tin (tin+τ*S)) :
    IntervalIntegrable (fun s => c*f (time tin τ s)) volume 0 S ∧
      (∫ s in 0..S,c*f (time tin τ s)) = (c/τ)*(∫ t in tin..tin+τ*S,f t) := by
  have hShift : IntervalIntegrable (fun u => f (tin+u)) volume 0 (τ*S) := by
    simpa only [sub_self,add_sub_cancel_left] using hI.comp_add_left tin
  have hBase : IntervalIntegrable (fun s => f (time tin τ s)) volume 0 S := by
    simpa only [time,zero_div,mul_div_cancel_left₀ S hτ.ne'] using hShift.comp_mul_left (c := τ)
  refine ⟨hBase.const_mul c,?_⟩
  simp only [time,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_mul _ hτ.ne',
    smul_eq_mul,mul_zero,add_zero,div_eq_mul_inv,mul_assoc]

theorem rotation_data {T τ S : ℝ} (hT : 0 < T) (hτ : 0 < τ) (hS : 0 ≤ S)
    {tin : ℝ} (htin : 0 ≤ tin) (hEnd : tin+τ*S ≤ T) {Ω : ℝ → ℝ}
    (hΩ : AbsolutelyContinuousOnInterval Ω 0 T) :
    AbsolutelyContinuousOnInterval (fun s => τ*Ω (time tin τ s)) 0 S ∧
      (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
        HasDerivAt (fun u => τ*Ω (time tin τ u)) (τ^2*deriv Ω (time tin τ s)) s ∧
        |deriv (fun u => τ*Ω (time tin τ u)) s| = τ^2*|deriv Ω (time tin τ s)|) ∧
      Integrable (fun s => |deriv (fun u => τ*Ω (time tin τ u)) s|)
        ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      (∫ s in 0..S,|deriv (fun u => τ*Ω (time tin τ u)) s|) =
        τ*(∫ t in tin..tin+τ*S,|deriv Ω t|) := by
  have hab : tin ≤ tin+τ*S := le_add_of_nonneg_right (mul_nonneg hτ.le hS)
  have hPrefix := hΩ.mono (show uIcc tin (tin+τ*S) ⊆ uIcc (0 : ℝ) T by
    rw [uIcc_of_le hab,uIcc_of_le hT.le]
    exact Icc_subset_Icc htin hEnd)
  have hShift : AbsolutelyContinuousOnInterval (fun u => Ω (tin+u)) 0 (τ*S) := by
    apply Flow.RestartedIntervalFlow.absolutelyContinuous_precomp_add
    simpa only [add_zero] using hPrefix
  have hTime : AbsolutelyContinuousOnInterval (fun s => Ω (time tin τ s)) 0 S := by
    have hh := ACTimeScaling.precomp_positive_mul (f := fun u => Ω (tin+u)) (a := 0) (b := S) hτ
      (by simpa only [mul_zero] using hShift)
    exact hh
  have hAC : AbsolutelyContinuousOnInterval (fun s => τ*Ω (time tin τ s)) 0 S := by
    simpa only [smul_eq_mul] using hTime.const_smul τ
  have hPhysical : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo tin (tin+τ*S))),
      HasDerivAt Ω (deriv Ω t) t := by
    filter_upwards [hPrefix.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact (ht (by simpa only [uIcc_of_le hab] using Ioo_subset_Icc_self htm)).hasDerivAt
  have hD : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
      HasDerivAt (fun u => τ*Ω (time tin τ u)) (τ^2*deriv Ω (time tin τ s)) s := by
    filter_upwards [ae_time hτ hPhysical] with s hs
    have hh := (hs.comp s (((hasDerivAt_id s).const_mul τ).const_add tin)).const_mul τ
    simpa only [Function.comp_def,time,pow_two,mul_one,mul_assoc,mul_left_comm,mul_comm] using! hh
  have hEq : (fun s => |deriv (fun u => τ*Ω (time tin τ u)) s|) =ᵐ[
      (volume : Measure ℝ).restrict (Icc 0 S)] (fun s => τ^2*|deriv Ω (time tin τ s)|) := by
    have hh : (fun s => |deriv (fun u => τ*Ω (time tin τ u)) s|) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo 0 S)] (fun s => τ^2*|deriv Ω (time tin τ s)|) := hD.mono (fun s hs => by
      change |deriv (fun u => τ*Ω (time tin τ u)) s| = τ^2*|deriv Ω (time tin τ s)|
      rw [hs.deriv,abs_mul,abs_of_nonneg (sq_nonneg τ)])
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  have hOriginalI : IntervalIntegrable (fun t => |deriv Ω t|) volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
    change Integrable (fun t => |deriv Ω t|) ((volume : Measure ℝ).restrict (Icc 0 T))
    simpa only [Real.norm_eq_abs] using CompactLabelScalarMaximum.integrable_norm_deriv hT hΩ
  have hPrefixI := hOriginalI.mono_set (show uIcc tin (tin+τ*S) ⊆ uIcc (0 : ℝ) T by
    rw [uIcc_of_le hab,uIcc_of_le hT.le]
    exact Icc_subset_Icc htin hEnd)
  have hScaled := weighted_integral hτ tin S (τ^2) hPrefixI
  have hII : Integrable (fun s => |deriv (fun u => τ*Ω (time tin τ u)) s|)
      ((volume : Measure ℝ).restrict (Icc 0 S)) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp hScaled.1).congr hEq.symm
  refine ⟨hAC,?_,hII,?_⟩
  · filter_upwards [hD] with s hs
    exact ⟨hs,by rw [hs.deriv,abs_mul,abs_of_nonneg (sq_nonneg τ)]⟩
  · have hEqO : (fun s => |deriv (fun u => τ*Ω (time tin τ u)) s|) =ᵐ[
        (volume : Measure ℝ).restrict (uIoc 0 S)] (fun s => τ^2*|deriv Ω (time tin τ s)|) := by
      rw [uIoc_of_le hS]
      exact hEq.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    rw [intervalIntegral.integral_congr_ae_restrict hEqO,hScaled.2]
    congr 1
    field_simp [hτ.ne']

end EulerLean.Patch.SourceNormalizationFrame
