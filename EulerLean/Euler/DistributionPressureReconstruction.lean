import EulerLean.Euler.SmoothedResidualDifferentiation
import EulerLean.Euler.ResidualTensorPairing
import EulerLean.Euler.DistributionPressureSource
import EulerLean.Euler.JointLpPressure
import EulerLean.Euler.MollifiedMomentumPairing
import EulerLean.Euler.SmoothedMomentumDivergence
import EulerLean.Euler.SmoothedMomentumCurl
import EulerLean.Euler.Incompressibility
import EulerLean.Euler.Definition11Representative

/-!
# Function-pressure reconstruction for the original unrestricted convention

For EVERY original real p>1, strong L1/Lp vorticity and canonicality supply
the actual finite global velocity exponent and one genuine joint Lr pressure.
Source momentum with an arbitrary distribution pressure supplies stream tests.
Actual time averaging, compact convolution, reflected tensor testing, Poisson,
incompressibility and div-curl Liouville derive full function-pressure momentum.
The existential conventions agree; an arbitrary incoming pressure distribution
is retained only through its tested spatial-gradient gauge law. No time-function
gauge, desired residual, support, extra strong-q or Euler existence is assumed.
Frozen Main and all predecessor interfaces are unchanged.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.DistributionPressureReconstruction
open Set Filter MeasureTheory CompactConvolutionLp SmoothedResidual
open scoped ENNReal Convolution Distributions

private theorem properties {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    {A B₁ Bᵢ : Plane → Plane} (hA : MemLp A (ENNReal.ofReal p) volume)
    (hB₁ : MemLp B₁ (ENNReal.ofReal q) volume) (hBᵢ : MemLp Bᵢ (ENNReal.ofReal q) volume) :
    ContDiff ℝ (⊤ : ℕ∞) (SmoothedResidual.residual ρ A B₁ Bᵢ) ∧
      Bornology.IsBounded (range (SmoothedResidual.residual ρ A B₁ Bᵢ)) ∧
      MemLp (convolve ρ A) (ENNReal.ofReal p) volume ∧
      MemLp (fun x => -convolve (directionalKernel ρ 1) B₁ x -
        convolve (directionalKernel ρ Complex.I) Bᵢ x) (ENNReal.ofReal q) volume ∧
      ∀ x : Plane, SmoothedResidual.residual ρ A B₁ Bᵢ x = convolve ρ A x +
        (-convolve (directionalKernel ρ 1) B₁ x - convolve (directionalKernel ρ Complex.I) Bᵢ x) := by
  have ha := smooth_bounded_Lp hp hA hρ hc
  have hb := smooth_bounded_Lp hq hB₁
    (contDiff_directionalKernel hρ 1) (hasCompactSupport_directionalKernel hc 1)
  have hi := smooth_bounded_Lp hq hBᵢ
    (contDiff_directionalKernel hρ Complex.I) (hasCompactSupport_directionalKernel hc Complex.I)
  have hbound : Bornology.IsBounded (range (SmoothedResidual.residual ρ A B₁ Bᵢ)) := by
    obtain ⟨a, hna⟩ := ha.2.2.2.2.exists_norm_le
    obtain ⟨b, hnb⟩ := hb.2.2.2.2.exists_norm_le
    obtain ⟨c, hnc⟩ := hi.2.2.2.2.exists_norm_le
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨a + b + c, ?_⟩
    rintro _ ⟨x, rfl⟩
    unfold SmoothedResidual.residual
    exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
      (by linarith [hna _ (mem_range_self x), hnb _ (mem_range_self x), hnc _ (mem_range_self x)])
  refine ⟨(ha.2.1.sub hb.2.1).sub hi.2.1, hbound, ?_, ?_, ?_⟩
  · exact ha.2.2.1
  · change MemLp (-convolve (directionalKernel ρ 1) B₁ -
      convolve (directionalKernel ρ Complex.I) Bᵢ) (ENNReal.ofReal q) volume
    exact hb.2.2.1.neg.sub hi.2.2.1
  · intro x
    unfold SmoothedResidual.residual
    abel

private theorem fderiv_residual_apply {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) {A B₁ Bᵢ : Plane → Plane}
    (hA : MemLp A (ENNReal.ofReal p) volume) (hB₁ : MemLp B₁ (ENNReal.ofReal q) volume) (hBᵢ : MemLp Bᵢ (ENNReal.ofReal q) volume)
    (x v : Plane) :
    fderiv ℝ (SmoothedResidual.residual ρ A B₁ Bᵢ) x v =
      convolve (directionalKernel ρ v) A x -
        convolve (directionalKernel (directionalKernel ρ 1) v) B₁ x -
        convolve (directionalKernel (directionalKernel ρ Complex.I) v) Bᵢ x := by
  have hha := ConvolutionDirectionalDerivative.hasFDerivAt_convolve (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal p by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
    hA hρ hc x
  have hhb := ConvolutionDirectionalDerivative.hasFDerivAt_convolve (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal q by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq)
    hB₁ (contDiff_directionalKernel hρ 1) (hasCompactSupport_directionalKernel hc 1) x
  have hhi := ConvolutionDirectionalDerivative.hasFDerivAt_convolve (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal q by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq)
    hBᵢ (contDiff_directionalKernel hρ Complex.I) (hasCompactSupport_directionalKernel hc Complex.I) x
  change fderiv ℝ (convolve ρ A - convolve (directionalKernel ρ 1) B₁ -
    convolve (directionalKernel ρ Complex.I) Bᵢ) x v = _
  rw [((hha.sub hhb).sub hhi).fderiv]
  simp only [sub_apply]
  rw [ConvolutionDirectionalDerivative.derivative_apply_eq_convolve (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal p by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
    hA hρ hc x v,
    ConvolutionDirectionalDerivative.derivative_apply_eq_convolve (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal q by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq)
      hB₁ (contDiff_directionalKernel hρ 1) (hasCompactSupport_directionalKernel hc 1) x v,
    ConvolutionDirectionalDerivative.derivative_apply_eq_convolve (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal q by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq)
      hBᵢ (contDiff_directionalKernel hρ Complex.I) (hasCompactSupport_directionalKernel hc Complex.I) x v]
  rfl


/-- Both real exponents are genuine finite positive exponents; actual
boundedness and the Lp+Lq decomposition precede the rigidity application. -/
private theorem eq_zero_of_div_curl {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    {A B₁ Bᵢ : Plane → Plane} (hA : MemLp A (ENNReal.ofReal p) volume)
    (hB₁ : MemLp B₁ (ENNReal.ofReal q) volume) (hBᵢ : MemLp Bᵢ (ENNReal.ofReal q) volume)
    (hdiv : ∀ x, LinearMap.trace ℝ Plane
      (fderiv ℝ (SmoothedResidual.residual ρ A B₁ Bᵢ) x).toLinearMap = 0)
    (hcurl : ∀ x, PlanarConvection.curlMap
      (fderiv ℝ (SmoothedResidual.residual ρ A B₁ Bᵢ) x) = 0) :
    SmoothedResidual.residual ρ A B₁ Bᵢ = 0 := by
  obtain ⟨hs, hb, hf, hg, he⟩ := properties hp hq hρ hc hA hB₁ hBᵢ
  exact PlanarDivCurl.eq_zero_of_bounded_lp_sum
    (hs.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
    hdiv hcurl hb (ne_of_gt (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le zero_lt_one hp)))
    ENNReal.ofReal_ne_top (ne_of_gt (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le zero_lt_one hq)))
    ENNReal.ofReal_ne_top hf hg (Eventually.of_forall he)

/-- The true derivative is the SAME residual with the differentiated
kernel; genuine smooth mixed derivatives commute at every physical point. -/
private theorem fderiv_residual_eq_directionalKernel {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    {A B₁ Bᵢ : Plane → Plane} (hA : MemLp A (ENNReal.ofReal p) volume)
    (hB₁ : MemLp B₁ (ENNReal.ofReal q) volume) (hBᵢ : MemLp Bᵢ (ENNReal.ofReal q) volume)
    (x v : Plane) :
    fderiv ℝ (SmoothedResidual.residual ρ A B₁ Bᵢ) x v =
      SmoothedResidual.residual (directionalKernel ρ v) A B₁ Bᵢ x := by
  rw [fderiv_residual_apply hp hq hρ hc hA hB₁ hBᵢ x v,
    SmoothedResidualDifferentiation.directionalKernel_comm hρ 1 v,
    SmoothedResidualDifferentiation.directionalKernel_comm hρ Complex.I v]
  rfl


private theorem path_bound {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → Plane → E} {p : ℝ≥0∞} {hp : 1 ≤ p} (hf : StrongLpPath f p hp volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, (eLpNorm (f t) p volume).toReal ≤ C := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨C, hC⟩ := (isCompact_range hf.continuous).isBounded.exists_norm_le
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro t ht
  have h := hC _ (mem_range_self (⟨t, ht⟩ : Icc (0 : ℝ) 1))
  rw [Lp.norm_toLp] at h
  exact h.trans (le_max_right _ _)

private theorem holder_product {r : ℝ} (hr : 0 < r) :
    ENNReal.HolderTriple (ENNReal.ofReal (2*r)) (ENNReal.ofReal (2*r))
      (ENNReal.ofReal r) := by
  constructor
  have h2 : 0 < 2*r := mul_pos (by norm_num) hr
  simp_rw [← ENNReal.ofReal_inv_of_pos h2]
  rw [← ENNReal.ofReal_add (inv_nonneg.mpr h2.le) (inv_nonneg.mpr h2.le),
    ← ENNReal.ofReal_inv_of_pos hr]
  congr 1
  field_simp [hr.ne']
  ring

private theorem row_bound {r : ℝ} (hr : 1 < r) {u : Plane → Plane} {P : Plane → ℝ}
    (hu : MemLp u (ENNReal.ofReal (2*r)) volume) (hP : MemLp P (ENNReal.ofReal r) volume)
    (l : Plane →L[ℝ] ℝ) (hl : ∀ z, ‖l z‖ ≤ ‖z‖) (e : Plane) (he : ‖e‖ ≤ 1) :
    MemLp (MomentumStress.row l e u P) (ENNReal.ofReal r) volume ∧
      (eLpNorm (MomentumStress.row l e u P) (ENNReal.ofReal r) volume).toReal ≤
        (eLpNorm u (ENNReal.ofReal (2*r)) volume).toReal^2 +
          (eLpNorm P (ENNReal.ofReal r) volume).toReal := by
  let : ENNReal.HolderTriple (ENNReal.ofReal (2*r)) (ENNReal.ofReal (2*r))
      (ENNReal.ofReal r) := holder_product (zero_lt_one.trans hr)
  have hlp := hu.continuousLinearMap_comp l
  have hrow : MemLp (fun x => l (u x) • u x) (ENNReal.ofReal r) volume := hu.smul hlp
  have hvec := hP.continuousLinearMap_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight e)
  have hb : eLpNorm (MomentumStress.row l e u P) (ENNReal.ofReal r) volume ≤
      eLpNorm (fun x => l (u x) • u x) (ENNReal.ofReal r) volume +
        eLpNorm (fun x => P x • e) (ENNReal.ofReal r) volume :=
    eLpNorm_add_le hrow.aestronglyMeasurable hvec.aestronglyMeasurable
      (one_le_ofReal_of_one_lt hr)
  have hrowBound : eLpNorm (fun x => l (u x) • u x) (ENNReal.ofReal r) volume ≤
      eLpNorm u (ENNReal.ofReal (2*r)) volume^2 := by
    have h := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (2*r))
      (q := ENNReal.ofReal (2*r)) (r := ENNReal.ofReal r)
      hu.aestronglyMeasurable hlp.aestronglyMeasurable
    have hm : eLpNorm (fun x => l (u x)) (ENNReal.ofReal (2*r)) volume ≤
        eLpNorm u (ENNReal.ofReal (2*r)) volume := eLpNorm_mono (fun x => hl (u x))
    simpa only [pow_two, Pi.smul_def'] using h.trans (mul_le_mul hm le_rfl bot_le bot_le)
  have hvecBound : eLpNorm (fun x => P x • e) (ENNReal.ofReal r) volume ≤
      eLpNorm P (ENNReal.ofReal r) volume := eLpNorm_mono (fun x => by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq (mul_one _))
  refine ⟨hrow.add hvec, ?_⟩
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hrow.eLpNorm_ne_top, hvec.eLpNorm_ne_top⟩) hb
  rw [ENNReal.toReal_add hrow.eLpNorm_ne_top hvec.eLpNorm_ne_top] at h
  exact h.trans (add_le_add
    (by simpa only [ENNReal.toReal_pow] using
      ENNReal.toReal_mono (ENNReal.pow_ne_top hu.eLpNorm_ne_top) hrowBound)
    (ENNReal.toReal_mono hP.eLpNorm_ne_top hvecBound))

/-- Genuine strong paths supply their OWN uniform norms. Holder and actual
joint measurability give honest Bochner averages of the velocity and both
stress rows, before smoothing. No average-membership or norm cap is supplied.
This is an analytic intermediate for the pressure reconstructed at r=sigma/2;
it does not assert the remaining Euler divergence/curl identities. -/
private theorem on_paths {r : ℝ} (hr : 1 < r)
    {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    {huExp : 1 ≤ ENNReal.ofReal (2*r)}
    (hu : StrongLpPath u (ENNReal.ofReal (2*r)) huExp volume)
    (hP : StrongLpPath P (ENNReal.ofReal r) (one_le_ofReal_of_one_lt hr) volume)
    (hum : AEStronglyMeasurable (Function.uncurry u)
      (BoundedEulerTimeAverages.timeMeasure.prod volume))
    (hPm : AEStronglyMeasurable (Function.uncurry P)
      (BoundedEulerTimeAverages.timeMeasure.prod volume))
    {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h) :
    MemLp (SmoothedTimeMomentum.velocityAverage u h) (ENNReal.ofReal (2*r)) volume ∧
      MemLp (SmoothedTimeMomentum.stressAverage u P h Complex.reCLM 1) (ENNReal.ofReal r) volume ∧
      MemLp (SmoothedTimeMomentum.stressAverage u P h Complex.imCLM Complex.I)
        (ENNReal.ofReal r) volume ∧
      ∀ (ρ : Plane → ℝ), ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
        ContDiff ℝ (⊤ : ℕ∞) (SmoothedTimeMomentum.residual u P h ρ) ∧
          Bornology.IsBounded (range (SmoothedTimeMomentum.residual u P h ρ)) ∧
          ∀ x v : Plane, fderiv ℝ (SmoothedTimeMomentum.residual u P h ρ) x v =
            SmoothedTimeMomentum.residual u P h (directionalKernel ρ v) x := by
  obtain ⟨Cu, hCu, hU⟩ := path_bound hu
  obtain ⟨Cp, hCp, hPP⟩ := path_bound hP
  obtain ⟨hi, hdi⟩ := ResidualTensorPairing.integrable_time_weights hh hhc
  have hsU : ∀ᵐ t ∂BoundedEulerTimeAverages.timeMeasure,
      MemLp (u t) (ENNReal.ofReal (2*r)) volume ∧
        (eLpNorm (u t) (ENNReal.ofReal (2*r)) volume).toReal ≤ Cu := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ⟨hu.memLp t (Ioo_subset_Icc_self ht), hU t (Ioo_subset_Icc_self ht)⟩
  have hsRow (l : Plane →L[ℝ] ℝ) (hl : ∀ z, ‖l z‖ ≤ ‖z‖) (e : Plane) (he : ‖e‖ ≤ 1) :
      ∀ᵐ t ∂BoundedEulerTimeAverages.timeMeasure,
        MemLp (MomentumStress.row l e (u t) (P t)) (ENNReal.ofReal r) volume ∧
          (eLpNorm (MomentumStress.row l e (u t) (P t)) (ENNReal.ofReal r) volume).toReal ≤
            Cu^2+Cp := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨hm, hb⟩ := row_bound hr (hu.memLp t ht') (hP.memLp t ht') l hl e he
    exact ⟨hm, hb.trans (add_le_add
      (pow_le_pow_left₀ ENNReal.toReal_nonneg (hU t ht') 2) (hPP t ht'))⟩
  have hp2 : 1 ≤ 2*r := by linarith
  have hA := TimeAveragedLp.weighted_average_memLp hp2 hum hdi hCu hsU
  have hR := TimeAveragedLp.weighted_average_memLp hr.le
    (MomentumStress.aestronglyMeasurable_row hum hPm Complex.reCLM 1) hi
    (show 0 ≤ Cu^2+Cp by positivity)
    (hsRow Complex.reCLM (fun z => Complex.abs_re_le_norm z) 1 (by simp))
  have hI := TimeAveragedLp.weighted_average_memLp hr.le
    (MomentumStress.aestronglyMeasurable_row hum hPm Complex.imCLM Complex.I) hi
    (show 0 ≤ Cu^2+Cp by positivity)
    (hsRow Complex.imCLM (fun z => Complex.abs_im_le_norm z) Complex.I (by simp))
  refine ⟨hA.2.1, hR.2.1, hI.2.1, ?_⟩
  intro ρ hρ hc
  have hp := properties hp2 hr.le hρ hc hA.2.1 hR.2.1 hI.2.1
  exact ⟨hp.1, hp.2.1, fderiv_residual_eq_directionalKernel hp2 hr.le hρ hc
    hA.2.1 hR.2.1 hI.2.1⟩


section Momentum
open WeakEquation BoundedEulerTimeAverages SmoothedTimeMomentum ResidualTensorPairing
open TensorMomentumTests TensorTestIntegration
variable {r : ℝ} (hr : 1 < r) {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
  {huExp : 1 ≤ ENNReal.ofReal (2*r)}
  (hu : StrongLpPath u (ENNReal.ofReal (2*r)) huExp volume)
  (hP : StrongLpPath P (ENNReal.ofReal r) (one_le_ofReal_of_one_lt hr) volume)
  (hum : AEStronglyMeasurable (Function.uncurry u) (timeMeasure.prod volume))
  (hPm : AEStronglyMeasurable (Function.uncurry P) (timeMeasure.prod volume))

include hr hu hP in
private theorem bounds :
    ∃ Cu Cs : ℝ, 0 ≤ Cu ∧ 0 ≤ Cs ∧
      (∀ᵐ t ∂timeMeasure, MemLp (u t) (ENNReal.ofReal (2*r)) volume ∧
        (eLpNorm (u t) (ENNReal.ofReal (2*r)) volume).toReal ≤ Cu) ∧
      (∀ᵐ t ∂timeMeasure, MemLp (MomentumStress.row Complex.reCLM 1 (u t) (P t))
        (ENNReal.ofReal r) volume ∧
        (eLpNorm (MomentumStress.row Complex.reCLM 1 (u t) (P t))
          (ENNReal.ofReal r) volume).toReal ≤ Cs) ∧
      (∀ᵐ t ∂timeMeasure, MemLp (MomentumStress.row Complex.imCLM Complex.I (u t) (P t))
        (ENNReal.ofReal r) volume ∧
        (eLpNorm (MomentumStress.row Complex.imCLM Complex.I (u t) (P t))
          (ENNReal.ofReal r) volume).toReal ≤ Cs) := by
  obtain ⟨Cu, hCu, hU⟩ := path_bound hu
  obtain ⟨Cp, hCp, hPP⟩ := path_bound hP
  refine ⟨Cu, Cu^2+Cp, hCu, by positivity, ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ⟨hu.memLp t (Ioo_subset_Icc_self ht), hU t (Ioo_subset_Icc_self ht)⟩
  all_goals
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' := Ioo_subset_Icc_self ht
  · obtain ⟨hm, hb⟩ := row_bound hr (hu.memLp t ht') (hP.memLp t ht')
      Complex.reCLM (fun z => Complex.abs_re_le_norm z) 1 (by simp)
    exact ⟨hm, hb.trans (add_le_add
      (pow_le_pow_left₀ ENNReal.toReal_nonneg (hU t ht') 2) (hPP t ht'))⟩
  · obtain ⟨hm, hb⟩ := row_bound hr (hu.memLp t ht') (hP.memLp t ht')
      Complex.imCLM (fun z => Complex.abs_im_le_norm z) Complex.I (by simp)
    exact ⟨hm, hb.trans (add_le_add
      (pow_le_pow_left₀ ENNReal.toReal_nonneg (hU t ht') 2) (hPP t ht'))⟩

include hr in
private theorem residual_eq_vector_integral
    (hu : AEStronglyMeasurable (Function.uncurry u) (timeMeasure.prod volume))
    (hP : AEStronglyMeasurable (Function.uncurry P) (timeMeasure.prod volume))
    {C6 C2 : ℝ} (hC6 : 0 ≤ C6) (hC2 : 0 ≤ C2)
    (hu6 : ∀ᵐ t ∂timeMeasure, MemLp (u t) (ENNReal.ofReal (2*r)) volume ∧ (eLpNorm (u t) (ENNReal.ofReal (2*r)) volume).toReal ≤ C6)
    (hs1 : ∀ᵐ t ∂timeMeasure, MemLp (MomentumStress.row Complex.reCLM 1 (u t) (P t)) (ENNReal.ofReal r) volume ∧
      (eLpNorm (MomentumStress.row Complex.reCLM 1 (u t) (P t)) (ENNReal.ofReal r) volume).toReal ≤ C2)
    (hsi : ∀ᵐ t ∂timeMeasure, MemLp (MomentumStress.row Complex.imCLM Complex.I (u t) (P t)) (ENNReal.ofReal r) volume ∧
      (eLpNorm (MomentumStress.row Complex.imCLM Complex.I (u t) (P t)) (ENNReal.ofReal r) volume).toReal ≤ C2)
    {h : ℝ → ℝ} (hh : Integrable h timeMeasure) (hdh : Integrable (deriv h) timeMeasure)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (vectorDensity u P h ρ x) (timeMeasure.prod volume) ∧
      SmoothedTimeMomentum.residual u P h ρ x =
        ∫ z : ℝ × Plane, vectorDensity u P h ρ x z ∂(timeMeasure.prod volume) := by
  have ha := convolve_average hu (show 1 < 2*r by linarith) hC6
    hu6 hdh hρ hc x
  have hb := convolve_average (F := fun t => MomentumStress.row Complex.reCLM 1 (u t) (P t))
    (MomentumStress.aestronglyMeasurable_row hu hP Complex.reCLM 1)
    hr hC2 hs1 hh
    (SmoothedResidual.contDiff_directionalKernel hρ 1) (SmoothedResidual.hasCompactSupport_directionalKernel hc 1) x
  have hi := convolve_average (F := fun t => MomentumStress.row Complex.imCLM Complex.I (u t) (P t))
    (MomentumStress.aestronglyMeasurable_row hu hP Complex.imCLM Complex.I)
    hr hC2 hsi hh
    (SmoothedResidual.contDiff_directionalKernel hρ Complex.I)
    (SmoothedResidual.hasCompactSupport_directionalKernel hc Complex.I) x
  have hj := (ha.1.sub hb.1).sub hi.1
  refine ⟨hj, ?_⟩
  change convolve ρ (velocityAverage u h) x -
    convolve (SmoothedResidual.directionalKernel ρ 1) (stressAverage u P h Complex.reCLM 1) x -
    convolve (SmoothedResidual.directionalKernel ρ Complex.I) (stressAverage u P h Complex.imCLM Complex.I) x = _
  unfold velocityAverage stressAverage
  rw [ha.2, hb.2, hi.2]
  have hsplit : (∫ z : ℝ × Plane, vectorDensity u P h ρ x z ∂(timeMeasure.prod volume)) =
      (∫ z : ℝ × Plane, deriv h z.1 • (ρ (x - z.2) • u z.1 z.2) ∂(timeMeasure.prod volume)) -
      (∫ z : ℝ × Plane, h z.1 • (SmoothedResidual.directionalKernel ρ 1 (x - z.2) •
        MomentumStress.row Complex.reCLM 1 (u z.1) (P z.1) z.2) ∂(timeMeasure.prod volume)) -
      (∫ z : ℝ × Plane, h z.1 • (SmoothedResidual.directionalKernel ρ Complex.I (x - z.2) •
        MomentumStress.row Complex.imCLM Complex.I (u z.1) (P z.1) z.2) ∂(timeMeasure.prod volume)) := by
    exact (integral_sub (ha.1.sub hb.1) hi.1).trans
      (congrArg (fun a : Plane => a - ∫ z : ℝ × Plane,
        h z.1 • (SmoothedResidual.directionalKernel ρ Complex.I (x - z.2) •
          MomentumStress.row Complex.imCLM Complex.I (u z.1) (P z.1) z.2) ∂(timeMeasure.prod volume))
        (integral_sub ha.1 hb.1))
  rw [hsplit, integral_prod _ ha.1, integral_prod _ hb.1, integral_prod _ hi.1]
  simp only [CompactConvolutionLp.convolve, convolution_eq_swap,
    ContinuousLinearMap.lsmul_apply, integral_smul]


include hr hu hP hum hPm in
private theorem pairing {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x e : Plane) :
    Integrable (momentumDensity u P (vectorTest h ρ x e)) spacetimeVolume ∧
      inner ℝ (SmoothedTimeMomentum.residual u P h ρ x) e =
        ∫ z, momentumDensity u P (vectorTest h ρ x e) z ∂spacetimeVolume := by
  obtain ⟨Cu, Cs, hCu, hCs, huS, hrS, hiS⟩ := bounds hr hu hP
  obtain ⟨hhi, hdhi⟩ := integrable_time_weights hh hhc
  obtain ⟨hi, heq⟩ := residual_eq_vector_integral hr hum hPm hCu hCs huS hrS hiS hhi hdhi hρ hc x
  have hl := (innerSL ℝ e).integrable_comp hi
  have hpoint (z : ℝ × Plane) : (innerSL ℝ e) (vectorDensity u P h ρ x z) =
      momentumDensity u P (vectorTest h ρ x e) z := by
    change inner ℝ e (vectorDensity u P h ρ x z) = _
    rw [real_inner_comm]
    exact inner_vectorDensity u P hh hρ x e z
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod]
  refine ⟨hl.congr (Eventually.of_forall hpoint), ?_⟩
  rw [heq, real_inner_comm]
  exact ((innerSL ℝ e).integral_comp_comm hi).symm.trans
    (integral_congr_ae (Eventually.of_forall hpoint))

include hr hu hP hum hPm in
private theorem derivative_pairing {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (x v e : Plane) :
    Integrable (momentumDensity u P (vectorTest h (directionalKernel ρ v) x e)) spacetimeVolume ∧
      inner ℝ (fderiv ℝ (SmoothedTimeMomentum.residual u P h ρ) x v) e =
        ∫ z, momentumDensity u P (vectorTest h (directionalKernel ρ v) x e) z ∂spacetimeVolume := by
  have hp := pairing hr hu hP hum hPm hh hhc (contDiff_directionalKernel hρ v)
    (hasCompactSupport_directionalKernel hc v) x e
  have he := (on_paths hr hu hP hum hPm hh hhc).2.2.2 ρ hρ hc
  exact ⟨hp.1, (congrArg (fun a : Plane => inner ℝ a e) (he.2.2 x v)).trans hp.2⟩


private def PoissonTests (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ ψ : Plane → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      Integrable (fun x => P t x * Laplacian.laplacian ψ x) volume ∧
      Integrable (fun x => fderiv ℝ (fderiv ℝ ψ) x (u t x) (u t x)) volume ∧
      (∫ x, P t x * Laplacian.laplacian ψ x) =
        -(∫ x, fderiv ℝ (fderiv ℝ ψ) x (u t x) (u t x))

private theorem linear_pairing (hd : IsWeaklyDivergenceFree u)
    {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhs : tsupport h ⊆ Ioo (0 : ℝ) 1)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (fun z : ℝ × Plane => deriv h z.1 * fderiv ℝ ρ (x-z.2) (u z.1 z.2))
        spacetimeVolume ∧
      (∫ z : ℝ × Plane, deriv h z.1 * fderiv ℝ ρ (x-z.2) (u z.1 z.2)
        ∂spacetimeVolume) = 0 := by
  have hdh : ContDiff ℝ (⊤ : ℕ∞) (deriv h) := hh.deriv'
  have htst := isInteriorTest_scalarTest hdh hhc.deriv (tsupport_deriv_subset.trans hhs) hρ hc x
  have heq : divergenceDensity u (scalarTest (deriv h) ρ x) =
      fun z => -(deriv h z.1 * fderiv ℝ ρ (x-z.2) (u z.1 z.2)) :=
    funext fun z => spatial_derivative_scalarTest hdh hρ x z _
  have hi := hd.tested_integrable _ htst
  have hz := hd.divergence_eq _ htst
  rw [heq] at hi hz
  refine ⟨hi.neg.congr (Eventually.of_forall fun z => neg_neg _), ?_⟩
  rw [integral_neg] at hz
  linarith

include hr hu hP hum hPm in
private theorem divergence_zero (hd : IsWeaklyDivergenceFree u) (hPois : PoissonTests u P)
    {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhs : tsupport h ⊆ Ioo (0 : ℝ) 1)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    LinearMap.trace ℝ Plane (fderiv ℝ (SmoothedTimeMomentum.residual u P h ρ) x) = 0 := by
  have hR := derivative_pairing hr hu hP hum hPm hh hhc hρ hc x 1 1
  have hI := derivative_pairing hr hu hP hum hPm hh hhc hρ hc x Complex.I Complex.I
  have hl := linear_pairing hd hh hhc hhs hρ hc x
  let n : ℝ × Plane → ℝ := fun z => h z.1 *
    (P z.1 z.2 * Laplacian.laplacian ρ (x-z.2) +
      fderiv ℝ (fderiv ℝ ρ) (x-z.2) (u z.1 z.2) (u z.1 z.2))
  have heq (z : ℝ × Plane) :
      momentumDensity u P (vectorTest h (directionalKernel ρ 1) x 1) z +
        momentumDensity u P (vectorTest h (directionalKernel ρ Complex.I) x Complex.I) z =
      deriv h z.1 * fderiv ℝ ρ (x-z.2) (u z.1 z.2) - n z :=
    SmoothedMomentumDivergence.sum_coordinate_tensor_densities u P hh hρ x z
  have hn : Integrable n spacetimeVolume := (hl.1.sub (hR.1.add hI.1)).congr
    (Eventually.of_forall fun z => by
      change deriv h z.1 * fderiv ℝ ρ (x-z.2) (u z.1 z.2) -
        (momentumDensity u P (vectorTest h (directionalKernel ρ 1) x 1) z +
          momentumDensity u P (vectorTest h (directionalKernel ρ Complex.I) x Complex.I) z) = n z
      rw [heq z]
      dsimp [n]
      ring)
  have hn0 : (∫ z, n z ∂spacetimeVolume) = 0 := by
    rw [Flow.spacetimeVolume_eq_restrictedTime_prod] at hn ⊢
    rw [integral_prod _ hn]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hψ := hPois t (Ioo_subset_Icc_self ht) (reflectedKernel ρ x)
      (contDiff_reflectedKernel hρ x) (hasCompactSupport_reflectedKernel hc x)
    simp_rw [SmoothedMomentumDivergence.laplacian_reflectedKernel hρ,
      SmoothedMomentumDivergence.hessian_reflectedKernel hρ] at hψ
    change (∫ y, h t * (P t y * Laplacian.laplacian ρ (x-y) +
      fderiv ℝ (fderiv ℝ ρ) (x-y) (u t y) (u t y))) = 0
    rw [integral_const_mul, integral_add hψ.1 hψ.2.1, hψ.2.2]
    ring
  have hs0 : (∫ z, momentumDensity u P (vectorTest h (directionalKernel ρ 1) x 1) z +
      momentumDensity u P (vectorTest h (directionalKernel ρ Complex.I) x Complex.I) z
        ∂spacetimeVolume) = 0 := by
    simp_rw [heq]
    rw [integral_sub hl.1 hn, hl.2, hn0, sub_self]
  rw [JacobianArea.trace_coordinates]
  have he₁ := hR.2
  have heI := hI.2
  simp [Complex.inner] at he₁ heI
  rw [he₁, heI, ← integral_add hR.1 hI.1]
  exact hs0

include hr hu hP hum hPm in
private theorem curl_zero {pressureDist : Distribution DistributionPressureSource.slab ℝ ⊤}
    (hm : DistributionPressureSource.HasMomentum u pressureDist)
    {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhs : tsupport h ⊆ Ioo (0 : ℝ) 1)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    PlanarConvection.curlMap (fderiv ℝ (SmoothedTimeMomentum.residual u P h ρ) x) = 0 := by
  have hp := DistributionPressureSource.stream_momentum hm
    (isInteriorTest_scalarTest hh hhc hhs hρ hc x)
  have heq : momentumDensity u P (TensorMomentumTests.streamTest h ρ x) =
      momentumDensity u (fun _ _ => 0) (TensorMomentumTests.streamTest h ρ x) :=
    funext (SmoothedMomentumCurl.momentumDensity_stream_pressure_eq u P hh hρ x)
  have hp' : Integrable (momentumDensity u P (TensorMomentumTests.streamTest h ρ x))
      spacetimeVolume ∧
      (∫ z, momentumDensity u P (TensorMomentumTests.streamTest h ρ x) z ∂spacetimeVolume) = 0 := by
    rw [heq]
    exact hp
  have hR := derivative_pairing hr hu hP hum hPm hh hhc hρ hc x 1 Complex.I
  have hI := derivative_pairing hr hu hP hum hPm hh hhc hρ hc x Complex.I 1
  have hc0 : (∫ z, momentumDensity u P (vectorTest h (directionalKernel ρ 1) x Complex.I) z -
      momentumDensity u P (vectorTest h (directionalKernel ρ Complex.I) x 1) z
        ∂spacetimeVolume) = 0 := by
    simp_rw [SmoothedMomentumCurl.momentumDensity_curl_combination u P hh hρ x]
    rw [integral_neg, hp'.2, neg_zero]
  rw [SmoothedMomentumCurl.curlMap_eq_inner, hR.2, hI.2, ← integral_sub hR.1 hI.1]
  exact hc0

include hr hu hP hum hPm in
private theorem zero_residual (hd : IsWeaklyDivergenceFree u) (hPois : PoissonTests u P)
    {pressureDist : Distribution DistributionPressureSource.slab ℝ ⊤}
    (hm : DistributionPressureSource.HasMomentum u pressureDist)
    {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhs : tsupport h ⊆ Ioo (0 : ℝ) 1)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    SmoothedTimeMomentum.residual u P h ρ = 0 := by
  obtain ⟨ha, hb, hi, _⟩ := on_paths hr hu hP hum hPm hh hhc
  exact eq_zero_of_div_curl (show 1 ≤ 2*r by linarith) hr.le hρ hc ha hb hi
    (divergence_zero hr hu hP hum hPm hd hPois hh hhc hhs hρ hc)
    (curl_zero hr hu hP hum hPm hm hh hhc hhs hρ hc)


include hr hu hP hum hPm in
private theorem momentum_from_poisson (hlocal : LocalEulerIntegrability u P)
    (hd : IsWeaklyDivergenceFree u) (hPois : PoissonTests u P)
    {pressureDist : Distribution DistributionPressureSource.slab ℝ ⊤}
    (hm : DistributionPressureSource.HasMomentum u pressureDist) : HasWeakEulerMomentum u P := by
  refine ⟨hlocal, fun _ hφ => momentumDensity_integrable hlocal hφ, ?_⟩
  intro φ hφ
  apply SpatialTestMollificationLimit.momentum_pairing_eq_zero_of_mollified hlocal hφ
  intro n
  rw [← integratedTest_mollifier_eq φ n]
  rw [(momentum_pairing_integratedTest hlocal hφ (MollifierApproximation.contDiff_mollifier n)
    (MollifierApproximation.hasCompactSupport_mollifier n)).2]
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro x
  let ρ := MollifierApproximation.mollifier n
  have hρ := MollifierApproximation.contDiff_mollifier n
  have hc := MollifierApproximation.hasCompactSupport_mollifier n
  have hR := InteriorTensorTests.interior_timeProfile hφ Complex.reCLM x
  have hI := InteriorTensorTests.interior_timeProfile hφ Complex.imCLM x
  have hpR := pairing hr hu hP hum hPm hR.1 hR.2.1 hρ hc x 1
  have hpI := pairing hr hu hP hum hPm hI.1 hI.2.1 hρ hc x Complex.I
  have hR0 : (∫ z, momentumDensity u P
      (vectorTest (InteriorTensorTests.timeProfile φ Complex.reCLM x) ρ x 1) z
        ∂spacetimeVolume) = 0 := by
    rw [← hpR.2, zero_residual hr hu hP hum hPm hd hPois hm
      hR.1 hR.2.1 hR.2.2 hρ hc]
    simp
  have hI0 : (∫ z, momentumDensity u P
      (vectorTest (InteriorTensorTests.timeProfile φ Complex.imCLM x) ρ x Complex.I) z
        ∂spacetimeVolume) = 0 := by
    rw [← hpI.2, zero_residual hr hu hP hum hPm hd hPois hm
      hI.1 hI.2.1 hI.2.2 hρ hc]
    simp
  change (∫ z, centerDensity u P φ ρ (x, z) ∂spacetimeVolume) = 0
  rw [funext (centerDensity_eq_coordinate_sum u P hφ.smooth hρ x),
    integral_add hpR.1 hpI.1, hR0, hI0, zero_add]

end Momentum


/-- For EVERY original real p>1, an actual distribution-pressure source
momentum equation admits a genuine jointly measurable finite-Lr FUNCTION
pressure for the SAME canonical velocity. The existing all-p pressure packet
is retained first; its true full momentum and spatial-gradient gauge law
are derived, rather than supplied as ordinary premises. -/
theorem canonical_exists_function_pressure {p : ℝ} (hp : 1 < p)
    {ω : ℝ → Plane → ℝ} {u : ℝ → Plane → Plane}
    (h1 : StrongLpPath ω 1 le_rfl volume)
    (hpω : StrongLpPath ω (ENNReal.ofReal p) (one_le_ofReal_of_one_lt hp) volume)
    (hcanonical : IsCanonicalVelocity ω u)
    {pressureDist : Distribution DistributionPressureSource.slab ℝ ⊤}
    (hm : DistributionPressureSource.HasMomentum u pressureDist) :
    let r := (min p (3/2 : ℝ)+1)/2
    ∃ hr : 1 < r, ∃ P : ℝ → Plane → ℝ,
      StronglyMeasurable (Function.uncurry P) ∧
      MemLp (Function.uncurry P) (ENNReal.ofReal r) WeakEquation.spacetimeVolume ∧
      LocallyIntegrableOn (Function.uncurry P) WeakEquation.spacetimeSlab ∧
      StrongLpPath P (ENNReal.ofReal r) (one_le_ofReal_of_one_lt hr) volume ∧
      (∀ t : ℝ, t ∉ Icc (0 : ℝ) 1 → ∀ x : Plane, P t x = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ ψ : Plane → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          Integrable (fun x => P t x * Laplacian.laplacian ψ x) volume ∧
          Integrable (fun x => fderiv ℝ (fderiv ℝ ψ) x (u t x) (u t x)) volume ∧
          (∫ x, P t x * Laplacian.laplacian ψ x) =
            -(∫ x, fderiv ℝ (fderiv ℝ ψ) x (u t x) (u t x))) ∧
      WeakEquation.HasWeakEulerMomentum u P ∧
      ∀ φ : TestFunction DistributionPressureSource.slab Plane ⊤,
        pressureDist (DistributionPressureSource.divergenceTest φ) =
          ∫ z, P z.1 z.2 * WeakEquation.spatialTestDivergence φ z
            ∂WeakEquation.spacetimeVolume := by
  let r := (min p (3/2 : ℝ)+1)/2
  obtain ⟨hr, P, hPm, hPr, hPlocal, hPath, hOutside, hPoisson⟩ :=
    JointLpPressure.canonical_exists_joint_pressure hp h1 hpω hcanonical
  have h2r : 2*r = min p (3/2 : ℝ)+1 := by dsimp only [r]; ring
  have h2r1 : 1 < 2*r := by change 1 < r at hr; linarith
  have hu : StrongLpPath u (ENNReal.ofReal (2*r)) (one_le_ofReal_of_one_lt h2r1) volume := by
    simpa only [h2r] using CanonicalGlobalLpContinuity.strongLpPath hp h1 hpω hcanonical
  have hlocal : WeakEquation.LocalEulerIntegrability u P :=
    ⟨hm.1.velocity, hm.1.velocity_sq, hPlocal⟩
  have hum : AEStronglyMeasurable (Function.uncurry u)
      (BoundedEulerTimeAverages.timeMeasure.prod volume) := by
    rw [← Flow.spacetimeVolume_eq_restrictedTime_prod]
    exact hm.1.velocity.aestronglyMeasurable
  have hd := hcanonical.isWeaklyDivergenceFree_of_strongL1 h1 hm.1.velocity
  have hMomentum := momentum_from_poisson hr hu hPath hum hPm.aestronglyMeasurable
    hlocal hd hPoisson hm
  refine ⟨hr, P, hPm, hPr, hPlocal, hPath, hOutside, hPoisson, hMomentum, ?_⟩
  intro φ
  have hs := hm.2 φ
  have hg := ((DistributionPressureSource.regular_iff hPlocal).mpr hMomentum).2 φ
  rw [DistributionPressureSource.regularPressure_apply] at hg
  simp only [DistributionPressureSource.divergenceTest_apply] at hg
  linarith

/-- Reverse Definition1.1 source interface under its natural unrestricted
pressure convention. Only the vorticity representative is selected; SAME
u/X/Y and every closed-time vorticity class are retained. No pressure gauge
is assumed to be a time function, and no extra evolution/PDE oracle appears. -/
theorem exists_evolution_of_distribution_momentum {p : ℝ} (hp : 1 < p)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} {u X Y : ℝ → Plane → Plane}
    (h1 : StrongLpPath ω 1 le_rfl volume)
    (hpω : StrongLpPath ω (ENNReal.ofReal p) (one_le_ofReal_of_one_lt hp) volume)
    (hcanonical : IsCanonicalVelocity ω u)
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (htransport : Flow.ExactTransport ω ω₀ X)
    {pressureDist : Distribution DistributionPressureSource.slab ℝ ⊤}
    (hm : DistributionPressureSource.HasMomentum u pressureDist) :
    ∃ e : LagrangianEulerEvolution p hp ω₀,
      e.velocity = u ∧ e.flow = X ∧ e.inverseFlow = Y ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ω t =ᵐ[volume] e.vorticity t := by
  obtain ⟨_, P, _, _, _, _, _, _, hmom, _⟩ :=
    canonical_exists_function_pressure hp h1 hpω hcanonical hm
  obtain ⟨e, heu, _, heX, heY, heω⟩ := exists_evolution_of_source_momentum hp h1 hpω
    hcanonical hflow htransport hmom.locallyIntegrable hmom.momentum_eq
  exact ⟨e, heu, heX, heY, heω⟩


/-- For the original strong L1/Lp canonical data at EVERY p>1, existence of
an unrestricted distribution pressure is equivalent to existence of a
locally integrable FUNCTION pressure, for the SAME velocity. This is an
existential convention equivalence, not identification of an arbitrary
pressure distribution with a function or a time-function gauge. -/
theorem exists_function_pressure_iff_distribution {p : ℝ} (hp : 1 < p)
    {ω : ℝ → Plane → ℝ} {u : ℝ → Plane → Plane}
    (h1 : StrongLpPath ω 1 le_rfl volume)
    (hpω : StrongLpPath ω (ENNReal.ofReal p) (one_le_ofReal_of_one_lt hp) volume)
    (hcanonical : IsCanonicalVelocity ω u) :
    (∃ P : ℝ → Plane → ℝ, WeakEquation.HasWeakEulerMomentum u P) ↔
      ∃ pressureDist : Distribution DistributionPressureSource.slab ℝ ⊤,
        DistributionPressureSource.HasMomentum u pressureDist := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨DistributionPressureSource.regularPressure P hP.locallyIntegrable.pressure,
      (DistributionPressureSource.regular_iff hP.locallyIntegrable.pressure).mpr hP⟩
  · rintro ⟨pressureDist, hm⟩
    obtain ⟨_, P, _, _, _, _, _, _, hP, _⟩ :=
      canonical_exists_function_pressure hp h1 hpω hcanonical hm
    exact ⟨P, hP⟩

end EulerLean.Euler.DistributionPressureReconstruction
