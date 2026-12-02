import EulerLean.Vortex.SaddleCoordinates
import EulerLean.Vortex.SourceSaddleRateLowerBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Actual source-box saddle coefficient differences

Source PDF p.53, Proposition5.5. Code coordinates are ordered (A,U,V),
while the manuscript writes (U,V,A). The coefficients below are the
ACTUAL integrals of the spatial derivative along the common source-box
segment. Convexity, derivative continuity and integrability precede FTC
and every coefficient estimate. Joint continuity follows by genuine
bounded domination on that same segment family, never from a pointwise
bound alone. No time derivative of the rate or its averages is taken.
The effective expanding coefficient is aTrig+Uquiet*B_U. Its lambda/2
lower bound requires the explicit small quiet-U guard; no weighted
comparison, phase, crossing or two-history PDE equation is assumed here.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceSaddleRateDifference
open Set MeasureTheory
open scoped Interval

abbrev Shape := ℝ × ℝ × ℝ
def segment (p q : Shape) (t : ℝ) : Shape := q+t • (p-q)
def average (p q : Shape) : Shape →L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ coordinateRate (segment p q t)

private theorem segment_mem {p q : Shape} (hp : p∈smallSaddleBox) (hq : q∈smallSaddleBox)
    {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) : segment p q t∈smallSaddleBox := by
  have hconv : Convex ℝ smallSaddleBox := (convex_Icc (𝕜:=ℝ) _ _).prod ((convex_Icc (𝕜:=ℝ) _ _).prod (convex_Icc (𝕜:=ℝ) _ _))
  have hh:=hconv hq hp (sub_nonneg.mpr ht.2) ht.1 (by ring : (1-t)+t=1)
  convert hh using 1
  dsimp only [segment]
  simp only [sub_smul,one_smul,smul_sub]
  abel

private theorem rate_smooth {p : Shape} (hp : p∈smallSaddleBox) :
    ContDiffAt ℝ (⊤ : ℕ∞) coordinateRate p := by
  exact (coordinateRate_smallChart_smooth_pos p.1 p.2.1 p.2.2
    (abs_le.mpr ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩)
    (abs_le.mpr ⟨by linarith [hp.2.1.1],hp.2.1.2⟩)
    (abs_le.mpr ⟨by linarith [hp.2.2.1],hp.2.2.2⟩)).1

private theorem derivative_continuous {p q : Shape} (hp : p∈smallSaddleBox) (hq : q∈smallSaddleBox) :
    ContinuousOn (fun t => fderiv ℝ coordinateRate (segment p q t)) (Icc (0 : ℝ) 1) := by
  intro t ht
  exact (((rate_smooth (segment_mem hp hq ht)).fderiv_right (m:=0) (by simp)).continuousAt.comp
    (by unfold segment;fun_prop)).continuousWithinAt

theorem difference {p q : Shape} (hp : p∈smallSaddleBox) (hq : q∈smallSaddleBox) :
    coordinateRate p-coordinateRate q = average p q (p-q) := by
  have hI : IntervalIntegrable (fun t => fderiv ℝ coordinateRate (segment p q t)) volume 0 1 :=
    (derivative_continuous hp hq).intervalIntegrable_of_Icc (by norm_num)
  have hD (t : ℝ) (ht : t∈uIcc (0 : ℝ) 1) :
      HasDerivAt (fun z => coordinateRate (segment p q z))
        (fderiv ℝ coordinateRate (segment p q t) (p-q)) t := by
    have hs : t∈Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    have hh := ((rate_smooth (segment_mem hp hq hs)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt t (((hasDerivAt_id t).smul_const (p-q)).const_add q)
    simpa only [segment,one_smul,Function.comp_def] using! hh
  have hE := intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    (((derivative_continuous hp hq).clm_apply continuousOn_const).intervalIntegrable_of_Icc (by norm_num))
  have he : q+(p-q)=p := by module
  change _=(∫ t in (0 : ℝ)..1, fderiv ℝ coordinateRate (segment p q t)) (p-q)
  rw [ContinuousLinearMap.intervalIntegral_apply hI]
  simpa only [segment,one_smul,zero_smul,add_zero,he] using hE.symm


def coefficientA (p q : Shape) : ℝ := average p q (1,0,0)
def coefficientU (p q : Shape) : ℝ := average p q (0,1,0)
def coefficientV (p q : Shape) : ℝ := average p q (0,0,1)
def effectiveRate (p q : Shape) : ℝ := coordinateRate p+q.2.1*coefficientU p q

theorem column_difference {p q : Shape} (hp : p∈smallSaddleBox) (hq : q∈smallSaddleBox) :
    coordinateRate p-coordinateRate q=coefficientA p q*(p.1-q.1)+
      coefficientU p q*(p.2.1-q.2.1)+coefficientV p q*(p.2.2-q.2.2) := by
  have he : p-q=(p.1-q.1) • (1,0,0)+(p.2.1-q.2.1) • (0,1,0)+
      (p.2.2-q.2.2) • (0,0,1) := by ext <;> simp
  rw [difference hp hq,he,map_add,map_add,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul,coefficientA,coefficientU,coefficientV]
  ring

theorem expanding_difference {p q : Shape} (hp : p∈smallSaddleBox) (hq : q∈smallSaddleBox) :
    coordinateRate p*p.2.1-coordinateRate q*q.2.1=
      effectiveRate p q*(p.2.1-q.2.1)+
      q.2.1*(coefficientV p q*(p.2.2-q.2.2)+coefficientA p q*(p.1-q.1)) := by
  calc
    _=coordinateRate p*(p.2.1-q.2.1)+(coordinateRate p-coordinateRate q)*q.2.1 := by ring
    _=_ := by rw [column_difference hp hq];unfold effectiveRate;ring

theorem exists_bound : ∃ C : ℝ,1≤C ∧∀ p∈smallSaddleBox,∀ q∈smallSaddleBox,
    IntervalIntegrable (fun t=>fderiv ℝ coordinateRate (segment p q t)) volume 0 1 ∧
    |coefficientA p q|+|coefficientU p q|+|coefficientV p q|≤C ∧
    |effectiveRate p q-coordinateRate p|≤C*|q.2.1| ∧
    (C*|q.2.1|≤1/16 →lambda/2≤effectiveRate p q) := by
  have hDa : ContinuousOn (fderiv ℝ coordinateRate) smallSaddleBox := by
    intro p hp
    exact ((rate_smooth hp).fderiv_right (m:=0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩:=isCompact_smallSaddleBox.exists_bound_of_continuousOn hDa
  let C:=3*max D 1
  have hOne : (1:ℝ)≤max D 1:=le_max_right _ _
  have hC : 1≤C := by dsimp only [C];linarith only [hOne]
  refine ⟨C,hC,?_⟩
  intro p hp q hq
  have hI : IntervalIntegrable (fun t=>fderiv ℝ coordinateRate (segment p q t)) volume 0 1:=
    (derivative_continuous hp hq).intervalIntegrable_of_Icc (by norm_num)
  have hAvg : ‖average p q‖≤max D 1 := by
    have hh:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
      (f:=fun t=>fderiv ℝ coordinateRate (segment p q t))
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
  have hBUC : |coefficientU p q|≤C := by linarith only [hBsum,abs_nonneg (coefficientA p q),abs_nonneg (coefficientV p q)]
  have hEff : |effectiveRate p q-coordinateRate p|≤C*|q.2.1| := by
    simpa only [effectiveRate,add_sub_cancel_left,abs_mul,mul_comm] using
      mul_le_mul_of_nonneg_right hBUC (abs_nonneg q.2.1)
  refine ⟨hI,hBsum,hEff,?_⟩
  intro hQuiet
  have hLow:=SourceSaddleRateLowerBound.three_halves_le p.1 p.2.1 p.2.2
    (abs_le.mpr ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩)
    (abs_le.mpr ⟨by linarith [hp.2.1.1],hp.2.1.2⟩)
    (abs_le.mpr ⟨by linarith [hp.2.2.1],hp.2.2.2⟩)
  have hSqrt : Real.sqrt 2≤23/16 := by
    have hh:=Real.sqrt_le_sqrt (show (2:ℝ)≤(23/16)^2 by norm_num)
    simpa only [Real.sqrt_sq (by norm_num : (0:ℝ)≤23/16)] using hh
  have hh:=(abs_le.mp (hEff.trans hQuiet)).1
  dsimp only [lambda]
  linarith only [hLow,hSqrt,hh]

theorem continuousOn_average : ContinuousOn (Function.uncurry average) (smallSaddleBox×ˢsmallSaddleBox) := by
  have hDa : ContinuousOn (fderiv ℝ coordinateRate) smallSaddleBox := by
    intro p hp
    exact ((rate_smooth hp).fderiv_right (m:=0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩:=isCompact_smallSaddleBox.exists_bound_of_continuousOn hDa
  let F:=fun p:Shape×Shape=>fun t:ℝ=>fderiv ℝ coordinateRate (segment p.1 p.2 t)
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
    have hC : ContinuousAt (fderiv ℝ coordinateRate) (segment p.1 p.2 t) :=
      ((rate_smooth (segment_mem hp.1 hp.2 ht)).fderiv_right (m:=0) (by simp)).continuousAt
    exact (ContinuousAt.comp (f:=fun z:Shape×Shape=>segment z.1 z.2 t)
      (g:=fderiv ℝ coordinateRate) (x:=p) hC hMap.continuousAt).continuousWithinAt
  have hh:=continuousOn_of_dominated hMeas hBound (integrable_const D) hCont
  apply hh.congr
  intro p hp
  change average p.1 p.2 = ∫t in Icc (0:ℝ) 1,F p t
  rw [average,intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]

theorem continuousOn_effectiveRate : ContinuousOn (Function.uncurry effectiveRate)
    (smallSaddleBox×ˢsmallSaddleBox) := by
  have ha : ContinuousOn (fun p:Shape×Shape=>coordinateRate p.1) (smallSaddleBox×ˢsmallSaddleBox) := by
    intro p hp
    exact ((rate_smooth hp.1).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  have hq : ContinuousOn (fun p:Shape×Shape=>p.2.2.1) (smallSaddleBox×ˢsmallSaddleBox) := by fun_prop
  simpa only [Function.uncurry,effectiveRate,coefficientU,Pi.add_apply,Pi.mul_apply] using!
    ha.add (hq.mul (continuousOn_average.clm_apply continuousOn_const))

end EulerLean.Vortex.SourceSaddleRateDifference
