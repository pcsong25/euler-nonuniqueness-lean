import EulerLean.Vortex.SourceSaddleRateDifference

/-!
# Actual stable internal coefficient and exact difference

Source printed54, stable part of (5.21). The SAME actual source-box
segment averages factor the negative stable row with lambda_st=aTrig+
Vquiet*B_V. One existing uniform constant precedes all shapes; every
parent output is retained. The lower bound uses its honest quiet-V guard.
No time derivative of a coefficient, PDE remainder or crossing is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceStableRateDifference
open Set MeasureTheory SourceSaddleRateDifference
open scoped Interval

def stableRate (p q:Shape):ℝ:=coordinateRate p+q.2.2*coefficientV p q

theorem stable_difference {p q:Shape} (hp:p∈smallSaddleBox) (hq:q∈smallSaddleBox):
    -coordinateRate p*p.2.2+coordinateRate q*q.2.2=
      -stableRate p q*(p.2.2-q.2.2)-
        q.2.2*(coefficientU p q*(p.2.1-q.2.1)+coefficientA p q*(p.1-q.1)):=by
  calc
    _= -coordinateRate p*(p.2.2-q.2.2)-(coordinateRate p-coordinateRate q)*q.2.2:=by ring
    _= _:=by rw [column_difference hp hq];unfold stableRate;ring

theorem exists_bound:∃C:ℝ,1≤C ∧∀p∈smallSaddleBox,∀q∈smallSaddleBox,
    (IntervalIntegrable (fun t=>fderiv ℝ coordinateRate (segment p q t)) volume 0 1 ∧
      |coefficientA p q|+|coefficientU p q|+|coefficientV p q|≤C ∧
      |effectiveRate p q-coordinateRate p|≤C*|q.2.1| ∧
      (C*|q.2.1|≤1/16→lambda/2≤effectiveRate p q)) ∧
    |stableRate p q-coordinateRate p|≤C*|q.2.2| ∧
    (C*|q.2.2|≤1/16→lambda/2≤stableRate p q):=by
  obtain ⟨C,hC,hBound⟩:=SourceSaddleRateDifference.exists_bound
  refine ⟨C,hC,?_⟩
  intro p hp q hq
  have hOld:=hBound p hp q hq
  have hBV:|coefficientV p q|≤C:=by
    linarith only [hOld.2.1,abs_nonneg (coefficientA p q),abs_nonneg (coefficientU p q)]
  have hEff:|stableRate p q-coordinateRate p|≤C*|q.2.2|:=by
    simpa only [stableRate,add_sub_cancel_left,abs_mul,mul_comm] using
      mul_le_mul_of_nonneg_right hBV (abs_nonneg q.2.2)
  refine ⟨hOld,hEff,?_⟩
  intro hQuiet
  have hLow:=SourceSaddleRateLowerBound.three_halves_le p.1 p.2.1 p.2.2
    (abs_le.mpr ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩)
    (abs_le.mpr ⟨by linarith [hp.2.1.1],hp.2.1.2⟩)
    (abs_le.mpr ⟨by linarith [hp.2.2.1],hp.2.2.2⟩)
  have hSqrt:Real.sqrt 2≤23/16:=by
    have hh:=Real.sqrt_le_sqrt (show (2:ℝ)≤(23/16)^2 by norm_num)
    simpa only [Real.sqrt_sq (by norm_num : (0:ℝ)≤23/16)] using hh
  have hh:=(abs_le.mp (hEff.trans hQuiet)).1
  dsimp only [lambda]
  linarith only [hLow,hSqrt,hh]

theorem continuousOn_stableRate:ContinuousOn (Function.uncurry stableRate)
    (smallSaddleBox×ˢsmallSaddleBox):=by
  have ha:ContinuousOn (fun p:Shape×Shape=>coordinateRate p.1) (smallSaddleBox×ˢsmallSaddleBox):=by
    intro p hp
    have hSmooth:=coordinateRate_smallChart_smooth_pos p.1.1 p.1.2.1 p.1.2.2
      (abs_le.mpr ⟨by linarith [hp.1.1.1],by linarith [hp.1.1.2]⟩)
      (abs_le.mpr ⟨by linarith [hp.1.2.1.1],hp.1.2.1.2⟩)
      (abs_le.mpr ⟨by linarith [hp.1.2.2.1],hp.1.2.2.2⟩)
    exact (ContinuousAt.comp (f:=fun z:Shape×Shape=>z.1) (g:=coordinateRate) (x:=p)
      hSmooth.1.continuousAt continuous_fst.continuousAt).continuousWithinAt
  have hq:ContinuousOn (fun p:Shape×Shape=>p.2.2.2) (smallSaddleBox×ˢsmallSaddleBox):=by fun_prop
  simpa only [Function.uncurry,stableRate,coefficientV,Pi.add_apply,Pi.mul_apply] using!
    ha.add (hq.mul (continuousOn_average.clm_apply continuousOn_const))

end EulerLean.Vortex.SourceStableRateDifference
