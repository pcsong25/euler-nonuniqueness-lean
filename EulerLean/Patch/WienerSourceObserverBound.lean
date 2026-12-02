/-
A valid WEAKER unit-eta²-Delta corollary of source3.19, PDF27/88.
The manuscript's stronger eta4Delta bound remains in AdmissibleObserver.
The fixed max1(96/R) depends only on radius before scale/path/history.
Actual continuation's existing restart/stop numerics imply96 J eta²/R<=1;
no additional eta-threshold shrink is used. The global observer consumer
supplies BOTH genuine weighted integrals and the original error identity
before its error is bounded. Delta is the original translated-gradient
norm, with continuity/integrability derived. No Delta derivative, local
slow growth, ODE, observer identity or comparison cap is supplied.
-/
import EulerLean.Patch.WienerAdmissibleObserver

noncomputable section
namespace EulerLean.Patch.WienerSourceObserverBound
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerAreaChart WienerAreaChartGeometry
open scoped Topology
local notation "E"=>Space ℤ

def observerConstant (R:ℝ):ℝ:=max 1 (96/R)

theorem one_le_observerConstant (R:ℝ):1≤observerConstant R:=le_max_left _ _

theorem source_bound {H η ε κ Λ J Q₀ L ρ R Mext eStop:ℝ} (hH:0≤H) (hρ:0≤ρ) (hη:0<η) (hκ:0<κ)
    (hR:0<R) (hEta:η≤(R/32)/16) (hMext:1≤Mext)
    (hRestartCap:J*η^2≤eStop/8) (hStopCap:eStop≤min ((R/32)/64) (1/1024:ℝ))
    {V:Fin 2→ℝ→Plane→Plane} {μ:Fin 2→ℝ→Plane→ℝ}
    {U:Fin 2→Set (ℝ×Plane)}
    (hAd:∀i,∀t∈Icc (0:ℝ) H,WienerAdmissiblePrefix.AdmissibleAt η ε κ Λ (J*η^2) Q₀ L (V i) (μ i) t)
    (hRange:∀t∈Icc (0:ℝ) H,ρ≤κ/2-Λ*t)
    (g:Fin 2→Icc (0:ℝ) H→E)
    (hModes:∀i,∀t:Icc (0:ℝ) H,coefficients (weight ρ 1) (g i t)=WienerIntrinsicProfile.modes η (μ i t))
    (hb:∀i,ContinuousOn (MaterialDiskForcingTime.firstMoment (μ i)) (Icc 0 H))
    (hU:∀i,IsOpen (U i)) (hV:∀i,ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry (V i)) (U i))
    (hDiv:∀i,∀p∈U i,LinearMap.trace ℝ Plane (fderiv ℝ (V i p.1) p.2).toLinearMap=0)
    (hCurl:∀i,∀p∈U i,PlanarConvection.curlMap (fderiv ℝ (V i p.1) p.2)=0)
    (hTube:∀i,∀t∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment (μ i) t) R,(t,x)∈U i)
    (hA:∀i,∀t∈Icc (0:ℝ) H,∀x∈Metric.sphere (MaterialDiskForcingTime.firstMoment (μ i) t) R,
      ‖fderiv ℝ (V i t) x‖≤Mext):
    let Δ:=TranslatedGradientDifference.norm R (V 0) (V 1)
      (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1))
    ContinuousOn Δ (Icc 0 H) ∧ IntervalIntegrable Δ volume 0 H ∧
      ∀t:Icc (0:ℝ) H,
        let D:=wienerNorm (κ/2-Λ*t) 1 (coefficients (weight ρ 1) (g 0 t-g 1 t))
        let O:=fun i:Fin 2=>(∫x:Plane,μ i t x • V i t x)-V i t (MaterialDiskForcingTime.firstMoment (μ i) t)
        (∀i,Integrable (fun x:Plane=>μ i t x • V i t x) volume ∧
          Integrable (fun y:Plane=>RadialAreaCentroid.density
            (WienerRadialChart.radius hρ (coordinate hρ (g i t))) y •
              V i t (MaterialDiskForcingTime.firstMoment (μ i) t+η • y)) volume ∧
          O i=RadialExteriorAveragingError.error η (V i t) (MaterialDiskForcingTime.firstMoment (μ i) t)
            (radialCoefficients hρ (g i t))) ∧
          ‖O 0-O 1‖≤observerConstant R*η^2*Mext*D+η^2*Δ t :=by
  have hEtaR:η≤R/4:=by linarith only [hEta,hR]
  have hStopReal:eStop≤1/1024:=hStopCap.trans (min_le_right _ _)
  have hCap:J*η^2≤1/1024:=by linarith only [hRestartCap,hStopReal]
  have hStopRadius:eStop≤R/2048:=by
    simpa only [div_div,show (32:ℝ)*64=2048 from by norm_num] using hStopCap.trans (min_le_left _ _)
  have hUnit:96*(J*η^2)/R≤1:=by
    apply (div_le_iff₀ hR).mpr
    linarith only [hRestartCap,hStopRadius,hR]
  have hOriginal:=WienerAdmissibleObserver.bound hH hρ hη hκ hR hEtaR
    (zero_le_one.trans hMext) hCap hAd hRange g hModes hb hU hV hDiv hCurl hTube hA
  refine ⟨hOriginal.1,hOriginal.2.1,?_⟩
  intro t
  refine ⟨(hOriginal.2.2 t).1,?_⟩
  dsimp only
  have hD:0≤wienerNorm (κ/2-Λ*t) 1 (coefficients (weight ρ 1) (g 0 t-g 1 t)):=
    tsum_nonneg (fun m=>mul_nonneg (weight_pos (κ/2-Λ*t) 1 m).le (norm_nonneg _))
  have hDelta:0≤TranslatedGradientDifference.norm R (V 0) (V 1)
      (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1)) t:=ENNReal.toReal_nonneg
  have hFirst:96*η^2/R*(Mext*wienerNorm (κ/2-Λ*t) 1
      (coefficients (weight ρ 1) (g 0 t-g 1 t)))≤observerConstant R*η^2*Mext*
        wienerNorm (κ/2-Λ*t) 1 (coefficients (weight ρ 1) (g 0 t-g 1 t)):=by
    have hh:=mul_le_mul_of_nonneg_right (le_max_right 1 (96/R))
      (mul_nonneg (sq_nonneg η) (mul_nonneg (zero_le_one.trans hMext) hD))
    dsimp only [observerConstant]
    ring_nf at hh ⊢
    exact hh
  have hSecond:96*η^2/R*(J*η^2*TranslatedGradientDifference.norm R (V 0) (V 1)
      (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1)) t)≤
        η^2*TranslatedGradientDifference.norm R (V 0) (V 1)
          (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1)) t:=by
    have hh:=mul_le_mul_of_nonneg_right hUnit (mul_nonneg (sq_nonneg η) hDelta)
    ring_nf at hh ⊢
    exact hh
  apply (hOriginal.2.2 t).2.trans
  rw [mul_add]
  exact add_le_add hFirst hSecond

end EulerLean.Patch.WienerSourceObserverBound
