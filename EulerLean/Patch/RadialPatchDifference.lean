/-
Actual radial-domain difference integrals, source PDF88 and the polar
identity preceding (7.21). Both literal pi^-1 weighted domain integrals
are genuinely L1 before the proved polar formula and signed radial
interval subtraction. No ordering of the crossing profiles is assumed.

The true density absolute difference is the difference of the max/min
profile densities. Their genuine area integrals yield an actual L1 bound,
which also controls bounded AE strongly measurable vector tests. The SAME
small selected chart supplies the radius difference and hence the bound
12*||g-h||, without assumed density or moment convergence. Generic profile
integrals become probability averages only when their actual mass is one.
No contour evolution, transport, time-dependent proportional estimate,
far-field Taylor remainder or complete Lemma3.4 is asserted here.
-/
import EulerLean.Patch.WienerRadiusGeometry
import EulerLean.Patch.RadialPatchMeanContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace EulerLean.Patch.RadialPatchDifference
open Set MeasureTheory Metric Euler
open scoped Interval

theorem weighted_polar {R:ℝ→ℝ} (hR:Continuous R) (hpos:∀θ,0<R θ)
    {F:Plane→Plane} (hF:Continuous F):
    Integrable (fun y:Plane=>RadialAreaCentroid.density R y • F y) volume ∧
      (∫y:Plane,RadialAreaCentroid.density R y • F y)=
        Real.pi⁻¹ • ∫θ in -Real.pi..Real.pi,∫r in (0:ℝ)..R θ,r • F (kernelCircle r θ) := by
  have he:(fun y:Plane=>RadialAreaCentroid.density R y • F y)=
      (RadialDomain.domain R).indicator (fun y:Plane=>Real.pi⁻¹ • F y):=by
    funext y
    by_cases hy:y∈RadialDomain.domain R <;>
      simp only [RadialAreaCentroid.density,indicator,hy,↓reduceIte,zero_smul]
  have hi:Integrable (fun y:Plane=>RadialAreaCentroid.density R y • F y) volume:=by
    rw [he]
    exact (RadialDomain.integrableOn_domain hR (hF.const_smul (Real.pi⁻¹:ℝ))).integrable_indicator
      (RadialDomain.measurableSet_domain hR)
  refine ⟨hi,?_⟩
  rw [he,integral_indicator (RadialDomain.measurableSet_domain hR),integral_smul,
    RadialDomain.integral_domain_polar hR hpos hF]

theorem shell_identity {R S:ℝ→ℝ} (hR:Continuous R) (hS:Continuous S)
    (hRp:∀θ,0<R θ) (hSp:∀θ,0<S θ) {F:Plane→Plane} (hF:Continuous F):
    Integrable (fun y:Plane=>RadialAreaCentroid.density R y • F y) volume ∧
    Integrable (fun y:Plane=>RadialAreaCentroid.density S y • F y) volume ∧
    IntervalIntegrable (fun θ=>∫r in S θ..R θ,r • F (kernelCircle r θ)) volume
      (-Real.pi) Real.pi ∧
    (∫y:Plane,RadialAreaCentroid.density R y • F y)-
      (∫y:Plane,RadialAreaCentroid.density S y • F y)=
        Real.pi⁻¹ • ∫θ in -Real.pi..Real.pi,∫r in S θ..R θ,r • F (kernelCircle r θ) := by
  have hf:Continuous (fun p:ℝ×ℝ=>p.2 • F (kernelCircle p.2 p.1)):=
    continuous_snd.smul (hF.comp (continuous_uncurry_kernelCircle.comp continuous_swap))
  have hRc:Continuous (fun θ=>∫r in (0:ℝ)..R θ,r • F (kernelCircle r θ)):=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf hR
  have hSc:Continuous (fun θ=>∫r in (0:ℝ)..S θ,r • F (kernelCircle r θ)):=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf hS
  have he (θ:ℝ):(∫r in (0:ℝ)..R θ,r • F (kernelCircle r θ))-
      (∫r in (0:ℝ)..S θ,r • F (kernelCircle r θ))=
      ∫r in S θ..R θ,r • F (kernelCircle r θ):=by
    apply intervalIntegral.integral_interval_sub_left
    · exact (continuous_id.smul (hF.comp ((continuous_id.prodMk continuous_const)
        |> continuous_uncurry_kernelCircle.comp))).intervalIntegrable _ _
    · exact (continuous_id.smul (hF.comp ((continuous_id.prodMk continuous_const)
        |> continuous_uncurry_kernelCircle.comp))).intervalIntegrable _ _
  have hJ:IntervalIntegrable (fun θ=>∫r in S θ..R θ,r • F (kernelCircle r θ)) volume
      (-Real.pi) Real.pi:=by
    have hh:Continuous (fun θ=>∫r in S θ..R θ,r • F (kernelCircle r θ)):=by
      apply (hRc.sub hSc).congr
      exact fun θ=>he θ
    exact hh.intervalIntegrable _ _
  have hRP:=weighted_polar hR hRp hF
  have hSP:=weighted_polar hS hSp hF
  refine ⟨hRP.1,hSP.1,hJ,?_⟩
  rw [hRP.2,hSP.2,←smul_sub,←intervalIntegral.integral_sub
    (hRc.intervalIntegrable _ _) (hSc.intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  exact fun θ _=>he θ

theorem density_abs_sub (R S:ℝ→ℝ) (y:Plane):
    |RadialAreaCentroid.density R y-RadialAreaCentroid.density S y|=
      RadialAreaCentroid.density (fun θ=>max (R θ) (S θ)) y-
        RadialAreaCentroid.density (fun θ=>min (R θ) (S θ)) y := by
  have hmax:y∈RadialDomain.domain (fun θ=>max (R θ) (S θ)) ↔
      y∈RadialDomain.domain R ∨ y∈RadialDomain.domain S:=by
    change ‖y‖<max (R (Complex.arg y)) (S (Complex.arg y)) ↔
      ‖y‖<R (Complex.arg y) ∨ ‖y‖<S (Complex.arg y)
    exact lt_max_iff
  have hmin:y∈RadialDomain.domain (fun θ=>min (R θ) (S θ)) ↔
      y∈RadialDomain.domain R ∧ y∈RadialDomain.domain S:=by
    change ‖y‖<min (R (Complex.arg y)) (S (Complex.arg y)) ↔
      ‖y‖<R (Complex.arg y) ∧ ‖y‖<S (Complex.arg y)
    exact lt_min_iff
  by_cases hR:y∈RadialDomain.domain R <;> by_cases hS:y∈RadialDomain.domain S <;>
    simp only [RadialAreaCentroid.density,indicator,hR,hS,hmax,hmin,↓reduceIte,
      or_true,or_false,and_true,and_false,
      sub_self,sub_zero,zero_sub,abs_zero,abs_neg,abs_of_pos (inv_pos.mpr Real.pi_pos)]

theorem integral_abs_density_sub_le {R S:ℝ→ℝ} (hR:Continuous R) (hS:Continuous S)
    (hRp:∀θ,0<R θ) (hSp:∀θ,0<S θ) (hR2:∀θ,R θ≤2) (hS2:∀θ,S θ≤2)
    {D:ℝ} (hDiff:∀θ,|R θ-S θ|≤D):
    Integrable (fun y:Plane=>|RadialAreaCentroid.density R y-RadialAreaCentroid.density S y|) volume ∧
      (∫y:Plane,|RadialAreaCentroid.density R y-RadialAreaCentroid.density S y|)≤4*D := by
  have hi:Integrable (fun y:Plane=>|RadialAreaCentroid.density R y-RadialAreaCentroid.density S y|) volume:=
    ((RadialAreaCentroid.integrable_density hR).sub (RadialAreaCentroid.integrable_density hS)).abs
  have hmax:Continuous (fun θ=>max (R θ) (S θ)):=hR.max hS
  have hmin:Continuous (fun θ=>min (R θ) (S θ)):=hR.min hS
  have hmaxp (θ:ℝ):0<max (R θ) (S θ):=lt_max_of_lt_left (hRp θ)
  have hminp (θ:ℝ):0<min (R θ) (S θ):=lt_min (hRp θ) (hSp θ)
  have hpoint (θ:ℝ):(max (R θ) (S θ))^2-(min (R θ) (S θ))^2≤4*D:=by
    have hsum2:R θ+S θ≤4:=by linarith only [hR2 θ,hS2 θ]
    have he:(max (R θ) (S θ))^2-(min (R θ) (S θ))^2=(R θ+S θ)*|R θ-S θ|:=by
      rcases le_total (R θ) (S θ) with hh|hh
      · rw [max_eq_right hh,min_eq_left hh,abs_of_nonpos (sub_nonpos.mpr hh)]
        ring
      · rw [max_eq_left hh,min_eq_right hh,abs_of_nonneg (sub_nonneg.mpr hh)]
        ring
    rw [he]
    exact mul_le_mul hsum2 (hDiff θ) (abs_nonneg _) (by norm_num)
  refine ⟨hi,?_⟩
  have hImax:IntervalIntegrable (fun θ:ℝ=>(max (R θ) (S θ))^2) volume (-Real.pi) Real.pi:=
    (hmax.pow 2).intervalIntegrable _ _
  have hImin:IntervalIntegrable (fun θ:ℝ=>(min (R θ) (S θ))^2) volume (-Real.pi) Real.pi:=
    (hmin.pow 2).intervalIntegrable _ _
  have he:(∫y:Plane,|RadialAreaCentroid.density R y-RadialAreaCentroid.density S y|)=
      (1/(2*Real.pi))*∫θ in -Real.pi..Real.pi,
        (max (R θ) (S θ))^2-(min (R θ) (S θ))^2:=by
    simp_rw [density_abs_sub]
    rw [integral_sub (RadialAreaCentroid.integrable_density hmax)
      (RadialAreaCentroid.integrable_density hmin),RadialAreaCentroid.mass hmax hmaxp,
      RadialAreaCentroid.mass hmin hminp,←mul_sub,←intervalIntegral.integral_sub hImax hImin]
  have hb:(∫θ in -Real.pi..Real.pi,
      (max (R θ) (S θ))^2-(min (R θ) (S θ))^2)≤4*D*(2*Real.pi):=by
    calc
      _ ≤ ∫θ in -Real.pi..Real.pi,(4*D:ℝ):=
        intervalIntegral.integral_mono_on (μ:=volume) (by linarith [Real.pi_pos])
          (hImax.sub hImin) (continuous_const.intervalIntegrable _ _) (fun θ _=>hpoint θ)
      _ = _:=by
        rw [intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0≤1/(2*Real.pi))).trans_eq (by
    field_simp)

theorem chart_radius_difference {ρ:ℝ} (hρ:0≤ρ) (g h:WeightedWienerSpace.Space ℤ)
    (hg:‖g‖≤1/64) (hh:‖h‖≤1/64) (θ:ℝ):
    |WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g) θ-
      WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ h) θ|≤3*‖g-h‖ := by
  let w:=CircularMultiplier.weight ρ 1
  have hw:∀m,1≤w m:=WienerProjections.one_le_weight hρ 1
  let L:=WienerAngularEvaluation.evaluation w hw (θ:AddCircle (2*Real.pi))
  have hEval:=WienerAngularEvaluation.norm_evaluate_le w hw
    (WienerChartProfileConvergence.radialState hρ g-WienerChartProfileConvergence.radialState hρ h)
    (θ:AddCircle (2*Real.pi))
  change ‖L (WienerChartProfileConvergence.radialState hρ g-
    WienerChartProfileConvergence.radialState hρ h)‖≤_ at hEval
  rw [map_sub] at hEval
  have hd:=WienerChartProfileConvergence.radialState_difference hρ g h hg hh
  rw [WienerJointRadius.radius_eq_reconstruction,WienerJointRadius.radius_eq_reconstruction,
    add_sub_add_left_eq_sub,←Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (hEval.trans hd)

theorem integrable_weighted_of_bound {R:ℝ→ℝ} (hR:Continuous R) (hR2:∀θ,R θ≤2)
    {U:ℝ} {F:Plane→Plane} (hF:AEStronglyMeasurable F volume)
    (hBound:∀y∈closedBall (0:Plane) 2,‖F y‖≤U):
    Integrable (fun y:Plane=>RadialAreaCentroid.density R y • F y) volume := by
  have hμ:=RadialAreaCentroid.integrable_density hR
  apply (hμ.mul_const U).mono' (hμ.aestronglyMeasurable.smul hF)
  filter_upwards [] with y
  change ‖RadialAreaCentroid.density R y • F y‖≤RadialAreaCentroid.density R y*U
  by_cases hy:y∈closedBall (0:Plane) 2
  · rw [norm_smul,Real.norm_of_nonneg (RadialPatchMeanContinuity.density_nonneg_le R y).1]
    exact mul_le_mul_of_nonneg_left (hBound y hy) (RadialPatchMeanContinuity.density_nonneg_le R y).1
  · rw [RadialPatchMeanContinuity.density_zero_outside hR2 hy,zero_smul,norm_zero,zero_mul]

theorem weighted_difference_of_bound {R S:ℝ→ℝ} (hR:Continuous R) (hS:Continuous S)
    (hRp:∀θ,0<R θ) (hSp:∀θ,0<S θ) (hR2:∀θ,R θ≤2) (hS2:∀θ,S θ≤2)
    {D U:ℝ} (hU:0≤U) (hDiff:∀θ,|R θ-S θ|≤D) {F:Plane→Plane}
    (hF:AEStronglyMeasurable F volume) (hBound:∀y∈closedBall (0:Plane) 2,‖F y‖≤U):
    Integrable (fun y:Plane=>RadialAreaCentroid.density R y • F y) volume ∧
    Integrable (fun y:Plane=>RadialAreaCentroid.density S y • F y) volume ∧
    ‖(∫y:Plane,RadialAreaCentroid.density R y • F y)-
      (∫y:Plane,RadialAreaCentroid.density S y • F y)‖≤4*U*D := by
  have hI:=integrable_weighted_of_bound hR hR2 hF hBound
  have hJ:=integrable_weighted_of_bound hS hS2 hF hBound
  have hAbs:=integral_abs_density_sub_le hR hS hRp hSp hR2 hS2 hDiff
  have hPt (y:Plane):‖RadialAreaCentroid.density R y • F y-
      RadialAreaCentroid.density S y • F y‖≤
      |RadialAreaCentroid.density R y-RadialAreaCentroid.density S y| * U:=by
    by_cases hy:y∈closedBall (0:Plane) 2
    · rw [←sub_smul,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hBound y hy) (abs_nonneg _)
    · rw [RadialPatchMeanContinuity.density_zero_outside hR2 hy,
        RadialPatchMeanContinuity.density_zero_outside hS2 hy]
      simp only [zero_smul,sub_self,norm_zero,abs_zero,zero_mul,le_refl]
  refine ⟨hI,hJ,?_⟩
  rw [←integral_sub hI hJ]
  calc
    _ ≤ ∫y:Plane,‖RadialAreaCentroid.density R y • F y-
      RadialAreaCentroid.density S y • F y‖:=norm_integral_le_integral_norm _
    _ ≤ ∫y:Plane,|RadialAreaCentroid.density R y-RadialAreaCentroid.density S y| * U:=
      integral_mono (hI.sub hJ).norm (hAbs.1.mul_const U) hPt
    _ = (∫y:Plane,|RadialAreaCentroid.density R y-RadialAreaCentroid.density S y|)*U:=
      integral_mul_const _ _
    _ ≤ 4*U*D:=(mul_le_mul_of_nonneg_right hAbs.2 hU).trans_eq (by ring)

theorem chart_weighted_difference {ρ:ℝ} (hρ:0≤ρ) (g h:WeightedWienerSpace.Space ℤ)
    (hg:‖g‖≤1/64) (hh:‖h‖≤1/64) {U:ℝ} (hU:0≤U) {F:Plane→Plane}
    (hF:AEStronglyMeasurable F volume) (hBound:∀y∈closedBall (0:Plane) 2,‖F y‖≤U):
    Integrable (fun y:Plane=>RadialAreaCentroid.density
      (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g)) y • F y) volume ∧
    Integrable (fun y:Plane=>RadialAreaCentroid.density
      (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ h)) y • F y) volume ∧
    ‖(∫y:Plane,RadialAreaCentroid.density
        (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g)) y • F y)-
      (∫y:Plane,RadialAreaCentroid.density
        (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ h)) y • F y)‖≤12*U*‖g-h‖ := by
  have hc (v:WeightedWienerSpace.Space ℤ):Continuous (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ v)):=
    (WienerAreaChartGeometry.contDiff_one_radius hρ v).continuous
  have hp (v:WeightedWienerSpace.Space ℤ) (hv:‖v‖≤1/64) (θ:ℝ):
      0<WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ v) θ:=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (WienerRadiusGeometry.radius_bounds hρ v hv θ).1
  have hi:=weighted_difference_of_bound (hc g) (hc h) (hp g hg) (hp h hh)
    (fun θ=>(WienerRadiusGeometry.radius_bounds hρ g hg θ).2)
    (fun θ=>(WienerRadiusGeometry.radius_bounds hρ h hh θ).2) hU
    (chart_radius_difference hρ g h hg hh) hF hBound
  refine ⟨hi.1,hi.2.1,?_⟩
  exact hi.2.2.trans_eq (by ring)

theorem chart_integral_abs_density_sub {ρ:ℝ} (hρ:0≤ρ) (g h:WeightedWienerSpace.Space ℤ)
    (hg:‖g‖≤1/64) (hh:‖h‖≤1/64):
    Integrable (fun y:Plane=>|RadialAreaCentroid.density
      (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g)) y-
      RadialAreaCentroid.density (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ h)) y|) volume ∧
    (∫y:Plane,|RadialAreaCentroid.density
      (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g)) y-
      RadialAreaCentroid.density (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ h)) y|)≤12*‖g-h‖ := by
  have hc (v:WeightedWienerSpace.Space ℤ):Continuous (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ v)):=
    (WienerAreaChartGeometry.contDiff_one_radius hρ v).continuous
  have hp (v:WeightedWienerSpace.Space ℤ) (hv:‖v‖≤1/64) (θ:ℝ):
      0<WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ v) θ:=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (WienerRadiusGeometry.radius_bounds hρ v hv θ).1
  have hi:=integral_abs_density_sub_le (hc g) (hc h) (hp g hg) (hp h hh)
    (fun θ=>(WienerRadiusGeometry.radius_bounds hρ g hg θ).2)
    (fun θ=>(WienerRadiusGeometry.radius_bounds hρ h hh θ).2)
    (chart_radius_difference hρ g h hg hh)
  exact ⟨hi.1,hi.2.trans_eq (by ring)⟩

end EulerLean.Patch.RadialPatchDifference
