import EulerLean.Vortex.SaddleCoordinates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Actual isolated phase rate as a function of the source coordinates

Source (2.7), p.13 and Proposition5.5, pp.53–54. The angular rate has
its original negative sign. The actual positive-branch inverse identifies
it with a function of (A,U,V), without a phase-ODE hypothesis.
The actual derivative integrals along the SAME convex source-box segment
are integrable before FTC. Their three columns have a uniform bound and
joint continuity by genuine bounded domination; no time derivative of
these coefficients is taken. This is the isolated-phase prerequisite of
(5.21), not the actual two-history Euler remainder comparison.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex
open Set

def shapePhaseRate (p:ℝ×ℝ×ℝ):ℝ:=
  -p.1/p.2.1^2-2*p.1*Real.cos p.2.2^2/(p.1^2+(p.2.1*Real.sin p.2.2)^2)

def coordinatePhaseRate (p:ℝ×ℝ×ℝ):ℝ:=shapePhaseRate (inverseSaddleShape p)

theorem shapePhaseRate_smooth {p:ℝ×ℝ×ℝ} (hA:0<p.1) (hR:0<p.2.1):
    ContDiffAt ℝ (⊤:ℕ∞) shapePhaseRate p:=by
  have hA':ContDiffAt ℝ (⊤:ℕ∞) (fun q:ℝ×ℝ×ℝ=>q.1) p:=contDiffAt_fst
  have hR':ContDiffAt ℝ (⊤:ℕ∞) (fun q:ℝ×ℝ×ℝ=>q.2.1) p:=contDiffAt_fst.comp p contDiffAt_snd
  have hφ:ContDiffAt ℝ (⊤:ℕ∞) (fun q:ℝ×ℝ×ℝ=>q.2.2) p:=contDiffAt_snd.comp p contDiffAt_snd
  have hden:0<p.1^2+(p.2.1*Real.sin p.2.2)^2:=add_pos_of_pos_of_nonneg (sq_pos_of_pos hA) (sq_nonneg _)
  exact (hA'.neg.div (hR'.pow 2) (pow_ne_zero 2 hR.ne')).sub
    (((contDiffAt_const.mul hA').mul (hφ.cos.pow 2)).div
      ((hA'.pow 2).add ((hR'.mul hφ.sin).pow 2)) hden.ne')

theorem coordinatePhaseRate_smallChart_smooth {p:ℝ×ℝ×ℝ} (hp:p∈smallSaddleBox):
    ContDiffAt ℝ (⊤:ℕ∞) coordinatePhaseRate p:=by
  have hd:=smallSaddleBox_subset_inverseSaddleDomain hp
  have hR:0<(inverseSaddleShape p).2.1:=inverseRadius_pos _ _ hd.1
  exact (shapePhaseRate_smooth (p:=inverseSaddleShape p) hd.1 hR).comp p
    (contDiffAt_inverseSaddleShape p.1 p.2.1 p.2.2 hd.2)

theorem actual_phase_eq_coordinatePhaseRate (θ₀:ℝ) (q:FullChartSmooth.AxesOffset)
    (hq:q∈LocalChart.physicalDomain θ₀):
    -Intrinsic.A q.1.1 q.1.2/Intrinsic.R q.1.1 q.1.2^2-
      2*Intrinsic.A q.1.1 q.1.2*Intrinsic.B q.1.1 q.1.2^2/
        (Intrinsic.R q.1.1 q.1.2^2*Intrinsic.Delta q.1.1 q.1.2)=
    coordinatePhaseRate (Intrinsic.A q.1.1 q.1.2,ActualSaddle.U q.1.1 q.1.2,ActualSaddle.V q.1.1 q.1.2):=by
  obtain ⟨hz,hw⟩:=LocalChart.physical_nonzero θ₀ q hq
  have hR:=Intrinsic.R_pos hz hw
  have hφ:=LocalChart.relativeAngle_mem_Ioo θ₀ q hq
  have hrel:=LocalChart.lifted_phase_relations θ₀ q hq.1 hR
  have hu:=ActualSaddle.U_eq_shapeU q.1.1 q.1.2 _ hq.1 hR hrel.1
  have hv:=ActualSaddle.V_eq_shapeV q.1.1 q.1.2 _ hq.1 hR hrel.1
  rw [coordinatePhaseRate,hu,hv,LocalChart.inverseSaddleShape_shapeCoordinates _ _ _ hq.1 hR hφ]
  dsimp only [shapePhaseRate]
  rw [Intrinsic.Delta_eq_A_sq_add_C_sq,hrel.1,hrel.2]
  field_simp

theorem ForwardChart.hasDerivAt_meanAngle_coordinatePhaseRate {z w:ℝ→Plane}{t θ₀:ℝ}
    (hz:HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw:HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hq:(((z t,w t),(0:Plane)))∈LocalChart.physicalDomain θ₀):
    HasDerivAt (fun s=>ForwardChart.meanAngle θ₀ (z s) (w s))
      (coordinatePhaseRate (Intrinsic.A (z t) (w t),ActualSaddle.U (z t) (w t),ActualSaddle.V (z t) (w t))) t:=by
  rw [←actual_phase_eq_coordinatePhaseRate θ₀ _ hq]
  exact ForwardChart.hasDerivAt_meanAngle hz hw hq


namespace SourcePhaseRateDifference
open MeasureTheory
open scoped Interval

abbrev Shape := ℝ × ℝ × ℝ
def segment (p q : Shape) (t : ℝ) : Shape := q+t • (p-q)
def average (p q : Shape) : Shape →L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ coordinatePhaseRate (segment p q t)

private theorem segment_mem {p q : Shape} (hp : p∈smallSaddleBox) (hq : q∈smallSaddleBox)
    {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) : segment p q t∈smallSaddleBox := by
  have hconv : Convex ℝ smallSaddleBox := (convex_Icc (𝕜:=ℝ) _ _).prod ((convex_Icc (𝕜:=ℝ) _ _).prod (convex_Icc (𝕜:=ℝ) _ _))
  have hh:=hconv hq hp (sub_nonneg.mpr ht.2) ht.1 (by ring : (1-t)+t=1)
  convert hh using 1
  dsimp only [segment]
  simp only [sub_smul,one_smul,smul_sub]
  abel

private theorem rate_smooth {p : Shape} (hp : p∈smallSaddleBox) :
    ContDiffAt ℝ (⊤ : ℕ∞) coordinatePhaseRate p := by
  exact coordinatePhaseRate_smallChart_smooth hp

private theorem derivative_continuous {p q : Shape} (hp : p∈smallSaddleBox) (hq : q∈smallSaddleBox) :
    ContinuousOn (fun t => fderiv ℝ coordinatePhaseRate (segment p q t)) (Icc (0 : ℝ) 1) := by
  intro t ht
  exact (((rate_smooth (segment_mem hp hq ht)).fderiv_right (m:=0) (by simp)).continuousAt.comp
    (by unfold segment;fun_prop)).continuousWithinAt

theorem difference {p q : Shape} (hp : p∈smallSaddleBox) (hq : q∈smallSaddleBox) :
    coordinatePhaseRate p-coordinatePhaseRate q = average p q (p-q) := by
  have hI : IntervalIntegrable (fun t => fderiv ℝ coordinatePhaseRate (segment p q t)) volume 0 1 :=
    (derivative_continuous hp hq).intervalIntegrable_of_Icc (by norm_num)
  have hD (t : ℝ) (ht : t∈uIcc (0 : ℝ) 1) :
      HasDerivAt (fun z => coordinatePhaseRate (segment p q z))
        (fderiv ℝ coordinatePhaseRate (segment p q t) (p-q)) t := by
    have hs : t∈Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    have hh := ((rate_smooth (segment_mem hp hq hs)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt t (((hasDerivAt_id t).smul_const (p-q)).const_add q)
    simpa only [segment,one_smul,Function.comp_def] using! hh
  have hE := intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    (((derivative_continuous hp hq).clm_apply continuousOn_const).intervalIntegrable_of_Icc (by norm_num))
  have he : q+(p-q)=p := by module
  change _=(∫ t in (0 : ℝ)..1, fderiv ℝ coordinatePhaseRate (segment p q t)) (p-q)
  rw [ContinuousLinearMap.intervalIntegral_apply hI]
  simpa only [segment,one_smul,zero_smul,add_zero,he] using hE.symm


def coefficientA (p q : Shape) : ℝ := average p q (1,0,0)
def coefficientU (p q : Shape) : ℝ := average p q (0,1,0)
def coefficientV (p q : Shape) : ℝ := average p q (0,0,1)

theorem column_difference {p q : Shape} (hp : p∈smallSaddleBox) (hq : q∈smallSaddleBox) :
    coordinatePhaseRate p-coordinatePhaseRate q=coefficientA p q*(p.1-q.1)+
      coefficientU p q*(p.2.1-q.2.1)+coefficientV p q*(p.2.2-q.2.2) := by
  have he : p-q=(p.1-q.1) • (1,0,0)+(p.2.1-q.2.1) • (0,1,0)+
      (p.2.2-q.2.2) • (0,0,1) := by ext <;> simp
  rw [difference hp hq,he,map_add,map_add,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul,coefficientA,coefficientU,coefficientV]
  ring

theorem exists_bound : ∃ C : ℝ,1≤C ∧∀ p∈smallSaddleBox,∀ q∈smallSaddleBox,
    IntervalIntegrable (fun t=>fderiv ℝ coordinatePhaseRate (segment p q t)) volume 0 1 ∧
    |coefficientA p q|+|coefficientU p q|+|coefficientV p q|≤C := by
  have hDa : ContinuousOn (fderiv ℝ coordinatePhaseRate) smallSaddleBox := by
    intro p hp
    exact ((rate_smooth hp).fderiv_right (m:=0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩:=isCompact_smallSaddleBox.exists_bound_of_continuousOn hDa
  let C:=3*max D 1
  have hOne : (1:ℝ)≤max D 1:=le_max_right _ _
  have hC : 1≤C := by dsimp only [C];linarith only [hOne]
  refine ⟨C,hC,?_⟩
  intro p hp q hq
  have hI : IntervalIntegrable (fun t=>fderiv ℝ coordinatePhaseRate (segment p q t)) volume 0 1:=
    (derivative_continuous hp hq).intervalIntegrable_of_Icc (by norm_num)
  have hAvg : ‖average p q‖≤max D 1 := by
    have hh:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
      (f:=fun t=>fderiv ℝ coordinatePhaseRate (segment p q t))
      (fun t ht=>by
        have ht' : t∈Ioc (0:ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using ht
        exact (hD _ (segment_mem hp hq ⟨ht'.1.le,ht'.2⟩)).trans (le_max_left D 1))
    simpa only [average,sub_zero,abs_one,mul_one] using hh
  have hEval (v:Shape) (hv:‖v‖=1): |average p q v|≤max D 1 := by
    simpa only [Real.norm_eq_abs,hv,mul_one] using
      (ContinuousLinearMap.le_opNorm (average p q) v).trans
        (mul_le_mul_of_nonneg_right hAvg (norm_nonneg v))
  have hBA : |coefficientA p q|≤max D 1 := hEval (1,0,0) (by simp)
  have hBU : |coefficientU p q|≤max D 1 := hEval (0,1,0) (by simp)
  have hBV : |coefficientV p q|≤max D 1 := hEval (0,0,1) (by simp)
  have hBsum : |coefficientA p q|+|coefficientU p q|+|coefficientV p q|≤C := by
    dsimp only [C];linarith only [hBA,hBU,hBV]
  exact ⟨hI,hBsum⟩

theorem continuousOn_average : ContinuousOn (Function.uncurry average) (smallSaddleBox×ˢsmallSaddleBox) := by
  have hDa : ContinuousOn (fderiv ℝ coordinatePhaseRate) smallSaddleBox := by
    intro p hp
    exact ((rate_smooth hp).fderiv_right (m:=0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩:=isCompact_smallSaddleBox.exists_bound_of_continuousOn hDa
  let F:=fun p:Shape×Shape=>fun t:ℝ=>fderiv ℝ coordinatePhaseRate (segment p.1 p.2 t)
  have hMeas (p:Shape×Shape) (hp:p∈smallSaddleBox×ˢsmallSaddleBox) :
      AEStronglyMeasurable (F p) (volume.restrict (Icc (0:ℝ) 1)) :=
    (derivative_continuous hp.1 hp.2).aestronglyMeasurable measurableSet_Icc
  have hBound (p:Shape×Shape) (hp:p∈smallSaddleBox×ˢsmallSaddleBox) :
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1),‖F p t‖≤D :=
    (ae_restrict_mem measurableSet_Icc).mono (fun t ht=>hD _ (segment_mem hp.1 hp.2 ht))
  have hCont : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1),
      ContinuousOn (fun p:Shape×Shape=>F p t) (smallSaddleBox×ˢsmallSaddleBox) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    intro p hp
    have hMap : Continuous (fun z:Shape×Shape=>segment z.1 z.2 t) := by unfold segment;fun_prop
    have hC : ContinuousAt (fderiv ℝ coordinatePhaseRate) (segment p.1 p.2 t) :=
      ((rate_smooth (segment_mem hp.1 hp.2 ht)).fderiv_right (m:=0) (by simp)).continuousAt
    exact (ContinuousAt.comp (f:=fun z:Shape×Shape=>segment z.1 z.2 t)
      (g:=fderiv ℝ coordinatePhaseRate) (x:=p) hC hMap.continuousAt).continuousWithinAt
  have hh:=continuousOn_of_dominated hMeas hBound (integrable_const D) hCont
  apply hh.congr
  intro p hp
  change average p.1 p.2 = ∫t in Icc (0:ℝ) 1,F p t
  rw [average,intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]

end SourcePhaseRateDifference
end EulerLean.Vortex
