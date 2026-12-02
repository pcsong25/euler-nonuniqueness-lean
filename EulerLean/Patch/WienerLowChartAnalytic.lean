import EulerLean.Patch.WienerLowChartStability
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Analyticity of the actual low Fourier chart

The polynomial on the right of source (7.14), p.82, is the actual continuous
complex Wiener convolution polynomial from `WienerLowChart`. Its derivative
is constructed from that continuous bilinear map, with norm at most
`3 * ‖r‖ + ‖r‖^2`. At the already constructed fixed-point chart the second
partial of `ell - Q(v + ell)` is `Id - DQ(v + ell)` and is genuinely
invertible by the Neumann-series units construction.

The primary analytic implicit-function theorem gives a local analytic graph.
The existing chart's proved continuity and fixed-point identity identify its
germ with that graph. Thus the SAME actual chart is complex analytic on the
open ball `‖v‖ < 1 / 16`; no new chart or analytic assumption is introduced.
Differentiating its genuine equation and absorbing the small derivative
proves `‖D ell(v)‖ ≤ 8 * ‖v‖` and the actual derivative at zero is zero.
These statements hold for every nonnegative exponential weight and natural
polynomial order; in particular order one gives the derivative assertion
on p.82. The previously proved chart gain supplies its quadratic order-two
bound. Restricting to high real coefficients gives the manuscript's real
low-mode chart. This module does not assert contour evolution or nonlinear
velocity estimates.
-/

noncomputable section
namespace EulerLean.Patch.WienerLowChartAnalytic
open Set Metric Filter WeightedWienerSpace WienerProjections WienerLowChart WienerLowChartStability
open scoped Topology ContDiff NNReal

local notation "E" => Space ℤ

variable {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ)

def polynomial (r : E) : E := rhs (square hρ k r) (cube hρ k r)

def differentialSquare (r : E) : E →L[ℂ] E :=
  productOperator hρ k r + (productOperator hρ k).flip r

def differentialCube (r : E) : E →L[ℂ] E :=
  (productOperator hρ k r).comp (differentialSquare hρ k r) +
    (productOperator hρ k).flip (square hρ k r)

def differential (r : E) : E →L[ℂ] E :=
  (-1 / 2 : ℂ) • zeroMode.comp (differentialSquare hρ k r) -
    firstModes.comp (differentialSquare hρ k r) +
    (-1 / 3 : ℂ) • firstModes.comp (differentialCube hρ k r)

theorem hasFDerivAt_square (r : E) : HasFDerivAt (square hρ k) (differentialSquare hρ k r) r := by
  have hh := (productOperator hρ k).hasFDerivAt.clm_apply (hasFDerivAt_id r)
  simpa only [square, differentialSquare, ContinuousLinearMap.comp_id, id_eq] using! hh

theorem hasFDerivAt_cube (r : E) : HasFDerivAt (cube hρ k) (differentialCube hρ k r) r := by
  have hh := (productOperator hρ k).hasFDerivAt.clm_apply (hasFDerivAt_square hρ k r)
  simpa only [cube, differentialCube] using! hh

theorem hasFDerivAt_polynomial (r : E) :
    HasFDerivAt (polynomial hρ k) (differential hρ k r) r := by
  have h0 := zeroMode.hasFDerivAt.comp r (hasFDerivAt_square hρ k r)
  have h1 := firstModes.hasFDerivAt.comp r (hasFDerivAt_square hρ k r)
  have h3 := firstModes.hasFDerivAt.comp r (hasFDerivAt_cube hρ k r)
  have hh := ((h0.const_smul (-1 / 2 : ℂ)).sub h1).add (h3.const_smul (-1 / 3 : ℂ))
  simpa only [polynomial, rhs, Function.comp_def, differential] using! hh

theorem contDiff_polynomial : ContDiff ℂ ω (polynomial hρ k) := by
  have hs : ContDiff ℂ ω (square hρ k) :=
    (productOperator hρ k).contDiff.clm_apply contDiff_id
  have hc : ContDiff ℂ ω (cube hρ k) :=
    (productOperator hρ k).contDiff.clm_apply hs
  exact (((zeroMode.contDiff.comp hs).const_smul (-1 / 2 : ℂ)).sub
    (firstModes.contDiff.comp hs)).add ((firstModes.contDiff.comp hc).const_smul (-1 / 3 : ℂ))

theorem norm_differentialSquare_apply (r z : E) :
    ‖differentialSquare hρ k r z‖ ≤ 2 * ‖r‖ * ‖z‖ := by
  change ‖productOperator hρ k r z + productOperator hρ k z r‖ ≤ _
  have hh := (norm_add_le _ _).trans (add_le_add
    (norm_product_le hρ k r z) (norm_product_le hρ k z r))
  nlinarith only [hh]

theorem norm_differentialCube_apply (r z : E) :
    ‖differentialCube hρ k r z‖ ≤ 3 * ‖r‖ ^ 2 * ‖z‖ := by
  change ‖productOperator hρ k r (differentialSquare hρ k r z) +
    productOperator hρ k z (square hρ k r)‖ ≤ _
  calc
    _ ≤ ‖productOperator hρ k r (differentialSquare hρ k r z)‖ +
        ‖productOperator hρ k z (square hρ k r)‖ := norm_add_le _ _
    _ ≤ ‖r‖ * ‖differentialSquare hρ k r z‖ + ‖z‖ * ‖square hρ k r‖ :=
      add_le_add (norm_product_le hρ k _ _) (norm_product_le hρ k _ _)
    _ ≤ ‖r‖ * (2 * ‖r‖ * ‖z‖) + ‖z‖ * ‖r‖ ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_differentialSquare_apply hρ k r z) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_square_le hρ k r) (norm_nonneg _))
    _ = _ := by ring

theorem differential_apply (r z : E) : differential hρ k r z =
    rhs (differentialSquare hρ k r z) (differentialCube hρ k r z) := rfl

theorem norm_differential_le (r : E) : ‖differential hρ k r‖ ≤ 3 * ‖r‖ + ‖r‖ ^ 2 := by
  apply (differential hρ k r).opNorm_le_bound (by positivity)
  intro z
  rw [differential_apply]
  calc
    _ ≤ (3 / 2 : ℝ) * ‖differentialSquare hρ k r z‖ +
        (1 / 3 : ℝ) * ‖differentialCube hρ k r z‖ := norm_rhs_le _ _
    _ ≤ (3 / 2 : ℝ) * (2 * ‖r‖ * ‖z‖) + (1 / 3 : ℝ) * (3 * ‖r‖ ^ 2 * ‖z‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_differentialSquare_apply hρ k r z) (by norm_num))
        (mul_le_mul_of_nonneg_left (norm_differentialCube_apply hρ k r z) (by norm_num))
    _ = _ := by ring

def equation (p : E × E) : E := p.2 - polynomial hρ k (p.1 + p.2)

def equationDerivative (p : E × E) : (E × E) →L[ℂ] E :=
  ContinuousLinearMap.snd ℂ E E - (differential hρ k (p.1 + p.2)).comp
    (ContinuousLinearMap.fst ℂ E E + ContinuousLinearMap.snd ℂ E E)

theorem contDiff_equation : ContDiff ℂ ω (equation hρ k) :=
  contDiff_snd.sub ((contDiff_polynomial hρ k).comp (contDiff_fst.add contDiff_snd))

theorem hasFDerivAt_equation (p : E × E) :
    HasFDerivAt (equation hρ k) (equationDerivative hρ k p) p := by
  have hadd : HasFDerivAt (fun q : E × E => q.1 + q.2)
      (ContinuousLinearMap.fst ℂ E E + ContinuousLinearMap.snd ℂ E E) p :=
    hasFDerivAt_fst.add hasFDerivAt_snd
  have hsnd : HasFDerivAt (Prod.snd : E × E → E) (ContinuousLinearMap.snd ℂ E E) p := hasFDerivAt_snd
  have hh := hsnd.sub ((hasFDerivAt_polynomial hρ k (p.1 + p.2)).comp p hadd)
  simpa only [equation, equationDerivative, Function.comp_def] using! hh

theorem second_partial (p : E × E) :
    (fderiv ℂ (equation hρ k) p).comp (ContinuousLinearMap.inr ℂ E E) =
      1 - differential hρ k (p.1 + p.2) := by
  rw [(hasFDerivAt_equation hρ k p).fderiv]
  ext z
  simp [equationDerivative]

theorem first_partial (p : E × E) :
    (fderiv ℂ (equation hρ k) p).comp (ContinuousLinearMap.inl ℂ E E) =
      -differential hρ k (p.1 + p.2) := by
  rw [(hasFDerivAt_equation hρ k p).fderiv]
  ext z
  simp [equationDerivative]

theorem norm_differential_at_chart (v : E) (hv : ‖v‖ ≤ 1 / 16) :
    ‖differential hρ k (v + chart hρ k v)‖ ≤ 4 * ‖v‖ := by
  have hr := norm_add_le_small v (chart hρ k v) hv (chart_spec hρ k v hv).1
  have hs : ‖v + chart hρ k v‖ ^ 2 ≤ (1 / 8 : ℝ) * ‖v + chart hρ k v‖ := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr.2) (norm_nonneg (v + chart hρ k v))]
  have hh := norm_differential_le hρ k (v + chart hρ k v)
  nlinarith only [hh, hs, hr.1, norm_nonneg v]

theorem second_partial_isInvertible (v : E) (hv : ‖v‖ ≤ 1 / 16) :
    ((fderiv ℂ (equation hρ k) (v, chart hρ k v)).comp
      (ContinuousLinearMap.inr ℂ E E)).IsInvertible := by
  rw [second_partial]
  have hnorm : ‖differential hρ k (v + chart hρ k v)‖ < 1 := by
    have hh := norm_differential_at_chart hρ k v hv
    linarith only [hh, hv]
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℂ E
    (Units.oneSub (differential hρ k (v + chart hρ k v)) hnorm), ?_⟩
  ext z
  rfl


theorem equation_chart (v : E) (hv : ‖v‖ ≤ 1 / 16) : equation hρ k (v, chart hρ k v) = 0 := by
  change chart hρ k v - phi hρ k v (chart hρ k v) = 0
  rw [(chart_spec hρ k v hv).2.2.1, sub_self]

theorem contDiffAt_chart (v : E) (hv : ‖v‖ < 1 / 16) :
    ContDiffAt ℂ ω (chart hρ k) v := by
  let p : E × E := (v, chart hρ k v)
  have hF : ContDiffAt ℂ ω (equation hρ k) p := (contDiff_equation hρ k).contDiffAt
  have hInv := second_partial_isInvertible hρ k v hv.le
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let ψ : E → E := hF.implicitFunction hn hInv
  have hψ : ContDiffAt ℂ ω ψ v := hF.contDiffAt_implicitFunction hn hInv
  have hEquiv := hF.eventually_apply_eq_iff_implicitFunction hn hInv
  have hS : v ∈ closedBall (0 : E) (1 / 16) := mem_closedBall_zero_iff.mpr hv.le
  have hNear : ∀ᶠ x : E in 𝓝 v, ‖x‖ < 1 / 16 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hv
  have hchart : ContinuousAt (chart hρ k) v :=
    ((chart_continuousOn hρ k) v hS).continuousAt
      (hNear.mono fun x hx => mem_closedBall_zero_iff.mpr hx.le)
  have hGraph : ContinuousAt (fun x : E => (x, chart hρ k x)) v := continuousAt_id.prodMk hchart
  have hLocal := hGraph.tendsto.eventually hEquiv
  have hSmall : ∀ᶠ x : E in 𝓝 v, ‖x‖ ≤ 1 / 16 := hNear.mono (fun _ hx => hx.le)
  have hGerm : chart hρ k =ᶠ[𝓝 v] ψ := by
    filter_upwards [hLocal, hSmall] with x hx hxSmall
    have hEq : equation hρ k (x, chart hρ k x) = equation hρ k p := by
      rw [equation_chart hρ k x hxSmall, equation_chart hρ k v hv.le]
    exact (hx.mp hEq).symm
  exact hψ.congr_of_eventuallyEq hGerm

theorem analyticAt_chart (v : E) (hv : ‖v‖ < 1 / 16) : AnalyticAt ℂ (chart hρ k) v :=
  (contDiffAt_chart hρ k v hv).analyticAt

theorem analyticOnNhd_chart : AnalyticOnNhd ℂ (chart hρ k) (ball 0 (1 / 16)) := by
  intro v hv
  exact analyticAt_chart hρ k v (mem_ball_zero_iff.mp hv)

theorem hasFDerivAt_chart (v : E) (hv : ‖v‖ < 1 / 16) :
    HasFDerivAt (chart hρ k) (fderiv ℂ (chart hρ k) v) v :=
  ((contDiffAt_chart hρ k v hv).differentiableAt (by simp)).hasFDerivAt

theorem differential_chart_identity (v : E) (hv : ‖v‖ < 1 / 16) (z : E) :
    fderiv ℂ (chart hρ k) v z =
      differential hρ k (v + chart hρ k v) (z + fderiv ℂ (chart hρ k) v z) := by
  have hGraph := (hasFDerivAt_id v).prodMk (hasFDerivAt_chart hρ k v hv)
  have hComp := (hasFDerivAt_equation hρ k (v, chart hρ k v)).comp v hGraph
  have hNear : ∀ᶠ x : E in 𝓝 v, ‖x‖ < 1 / 16 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hv
  have hGerm : (fun x : E => equation hρ k (x, chart hρ k x)) =ᶠ[𝓝 v]
      (fun _ => (0 : E)) := hNear.mono fun x hx => equation_chart hρ k x hx.le
  have hZero : HasFDerivAt (fun x : E => equation hρ k (x, chart hρ k x))
      (0 : E →L[ℂ] E) v := (hasFDerivAt_const (0 : E) v).congr_of_eventuallyEq hGerm
  have hEq := congrArg (fun A : E →L[ℂ] E => A z) (hComp.unique hZero)
  change fderiv ℂ (chart hρ k) v z -
    differential hρ k (v + chart hρ k v) (z + fderiv ℂ (chart hρ k) v z) = 0 at hEq
  exact sub_eq_zero.mp hEq

theorem norm_fderiv_chart_le (v : E) (hv : ‖v‖ < 1 / 16) :
    ‖fderiv ℂ (chart hρ k) v‖ ≤ 8 * ‖v‖ := by
  apply (fderiv ℂ (chart hρ k) v).opNorm_le_bound (by positivity)
  intro z
  let T : E →L[ℂ] E := differential hρ k (v + chart hρ k v)
  have hT : ‖T‖ ≤ 4 * ‖v‖ := norm_differential_at_chart hρ k v hv.le
  have hThalf : ‖T‖ ≤ 1 / 2 := by linarith only [hT, hv]
  have hId := differential_chart_identity hρ k v hv z
  change fderiv ℂ (chart hρ k) v z = T (z + fderiv ℂ (chart hρ k) v z) at hId
  have hBound : ‖fderiv ℂ (chart hρ k) v z‖ ≤
      ‖T‖ * (‖z‖ + ‖fderiv ℂ (chart hρ k) v z‖) := by
    calc
      _ = ‖T (z + fderiv ℂ (chart hρ k) v z)‖ := congrArg norm hId
      _ ≤ ‖T‖ * ‖z + fderiv ℂ (chart hρ k) v z‖ := T.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg T)
  have h1 := mul_le_mul_of_nonneg_right hT (norm_nonneg z)
  have h2 := mul_le_mul_of_nonneg_right hThalf (norm_nonneg (fderiv ℂ (chart hρ k) v z))
  nlinarith only [hBound, h1, h2]

theorem fderiv_chart_zero : fderiv ℂ (chart hρ k) 0 = 0 := by
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa only [norm_zero, mul_zero] using
    norm_fderiv_chart_le hρ k 0 (by norm_num)) (norm_nonneg _)

theorem hasFDerivAt_chart_zero : HasFDerivAt (chart hρ k) (0 : E →L[ℂ] E) (0 : E) := by
  rw [← fderiv_chart_zero hρ k]
  exact hasFDerivAt_chart hρ k 0 (by norm_num)

end EulerLean.Patch.WienerLowChartAnalytic
