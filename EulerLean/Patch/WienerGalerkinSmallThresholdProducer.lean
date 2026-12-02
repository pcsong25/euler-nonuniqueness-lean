/-
A genuine finite coupled producer with a SMALL strip-shrink speed,
source PDF86--87 nonzero-initial continuation prerequisite. The existing
actual real finite curves and their original closed ODE are constructed
before ALL cutoffs. The NEW variable-threshold first-contact theorem is
then applied to those SAME curves, independently of their earlier coarse
moving-strip bound. The retained speed is exactly
v=(3/2)*(32768*|epsilon|*eStop+2000*A*eta^2)+eStop.

Thus eStop=Kloc*eta^2 makes the speed proportional to eta^2. The true moving
norm is <=||g0||+2000*A*eta^2*t and <eStop, and actual centroid confinement
and the original initial physical coefficients are retained. No future
weighted bound, material derivative along approximants, new center,
infinite-cutoff limit or uniform-in-eta lower lifespan is assumed or
claimed. The local horizon and speed precede ALL Fourier cutoffs.
-/
import EulerLean.Patch.WienerGalerkinInitialUniformExistence
import EulerLean.Patch.WienerGalerkinStoppedGrowth

noncomputable section
namespace EulerLean.Patch.WienerGalerkinSmallThresholdProducer
open Set Filter Metric Euler WeightedWienerSpace WienerCoupledGalerkin WienerRealGalerkinState
open WienerGalerkinDiskState WienerFiniteRadiusLift WienerFiniteRadiusLinear
local notation "E"=>Space ℤ

theorem exists_uniform_curves (ε:ℝ) {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4)
    (g₀:E) (hReal:WienerReality.reality g₀=g₀) {P:ℝ} (hP:0<P)
    {S:Set Plane} (hS:IsOpen S) (hconv:Convex ℝ S) {V:ℝ→Plane→Plane}
    (hV:ContinuousOn (Function.uncurry V) (Icc 0 P ×ˢ S))
    (hDV:∀t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv:∀t∈Icc 0 P,∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl:∀t∈Icc 0 P,∀x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b:Plane} {r R A η eStop:ℝ} (hr:0<r) (hR:0<R) (hA0:0≤A)
    (hballs:∀c∈closedBall b r,closedBall c R⊆S)
    (hA:∀t∈Icc 0 P,∀x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη:0<η) (hηR:η≤R/4) (hStop0:0<eStop)
    (hStopCap:eStop≤min (r/8) (1/1024:ℝ)) (hInitial:‖g₀‖≤eStop/8):
    ∃T>0,η^2*T≤P ∧ ∃v>0,
      v=(3/2:ℝ)*(32768*|ε| *eStop+2000*A*η^2)+eStop ∧
      (∀t∈Icc (0:ℝ) T,κ/2≤κ-v*t ∧ κ-v*t≤κ) ∧
      ∀N:ℕ,∃γ:ℝ→states N,
        γ 0=WienerGalerkinInitialCurve.initialState N b
          (WienerRadiusRestriction.radiusOperator hκ.le 1 g₀)
          (WienerChartRadiusCompatibility.preserves_reality hκ.le g₀ hReal) ∧
        ContDiffOn ℝ 1 γ (Ioo (-1:ℝ) (T+1)) ∧
        ∀t∈Icc (0:ℝ) T,
          HasDerivAt γ (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t ∧
          ‖((γ t:State N).2:E)‖<eStop ∧ ‖(γ t:State N).1-b‖<r ∧
          ‖lift (κ-v*t) N ((γ t:State N).2:E)‖≤‖g₀‖+2000*A*η^2*t ∧
          ‖lift (κ-v*t) N ((γ t:State N).2:E)‖<eStop:=by
  have hInitialOld:‖g₀‖≤min (r/8) (1/1024:ℝ)/8:=
    hInitial.trans (by linarith only [hStopCap])
  obtain ⟨T₀,hT₀,hTP₀,v₀,hv₀,hρ₀,hCurves⟩:=
    WienerGalerkinInitialUniformExistence.exists_uniform_curves ε hκ hκmax g₀ hReal hP
      hS hconv hV hDV hdiv hcurl hr hR hA0 hballs hA hη hηR hInitialOld
  choose γ hγ₀ hγC hγ using hCurves
  let B:ℝ:=2000*A*η^2
  have hB:0≤B:=by dsimp only [B]; positivity
  let v:ℝ:=(3/2:ℝ)*(32768*|ε| *eStop+B)+eStop
  have hv:0<v:=by dsimp only [v]; positivity
  let T:ℝ:=min T₀ (min ((κ/2)/v) (eStop/(8*(B+eStop))))
  have hT:0<T:=lt_min hT₀ (lt_min (by positivity) (by positivity))
  have hTT:T≤T₀:=min_le_left _ _
  have hVT:v*T≤κ/2:=by
    have hh:T≤(κ/2)/v:=(min_le_right T₀ _).trans (min_le_left _ _)
    have hm:=(le_div_iff₀ hv).mp hh
    nlinarith only [hm]
  have hBT:B*T≤eStop/8:=by
    have hh:T≤eStop/(8*(B+eStop)):=(min_le_right T₀ _).trans (min_le_right _ _)
    have hm:=(le_div_iff₀ (by positivity : (0:ℝ)<8*(B+eStop))).mp hh
    have hst:=mul_nonneg hStop0.le hT.le
    nlinarith only [hm,hst]
  have hStrip (t:ℝ) (ht:t∈Icc (0:ℝ) T):κ/2≤κ-v*t ∧ κ-v*t≤κ:=by
    have hh:=(mul_le_mul_of_nonneg_left ht.2 hv.le).trans hVT
    have hn:=mul_nonneg hv.le ht.1
    constructor <;> linarith only [hh,hn]
  have ht₀ (t:ℝ) (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) T₀:=⟨ht.1,ht.2.trans hTT⟩
  have hphys (t:ℝ) (ht:t∈Icc (0:ℝ) T):η^2*t∈Icc (0:ℝ) P:=
    ⟨mul_nonneg (sq_nonneg η) ht.1,(mul_le_mul_of_nonneg_left (ht₀ t ht).2 (sq_nonneg η)).trans hTP₀⟩
  refine ⟨T,hT,(mul_le_mul_of_nonneg_left hTT (sq_nonneg η)).trans hTP₀,v,hv,rfl,hStrip,?_⟩
  intro N
  have hC:ContDiffOn ℝ 1 (γ N) (Icc (0:ℝ) T):=(hγC N).mono (by
    intro t ht
    constructor <;> linarith only [ht.1,ht.2,hTT])
  have hcenter (t:ℝ) (ht:t∈Icc (0:ℝ) T):(γ N t:State N).1∈closedBall b r:=
    ball_subset_closedBall (mem_ball_iff_norm.mpr (hγ N t (ht₀ t ht)).2.2.1)
  have hi:‖lift κ N ((γ N 0:State N).2:E)‖≤‖g₀‖:=by
    rw [hγ₀ N]
    exact WienerGalerkinInitialProjection.initial_norm_bound hκ.le N g₀
  have hStop64:eStop≤1/64:=hStopCap.trans ((min_le_right _ _).trans (by norm_num))
  have hAbs:32768*|ε| *eStop+2000*A*η^2≤(2/3:ℝ)*v:=by
    change 32768*|ε| *eStop+B≤(2/3:ℝ)*v
    dsimp only [v]
    nlinarith only [hStop0]
  have hBudget:‖lift κ N ((γ N 0:State N).2:E)‖+2000*A*η^2*T<eStop:=by
    change ‖lift κ N ((γ N 0:State N).2:E)‖+B*T<eStop
    linarith only [hi,hInitial,hBT,hStop0]
  have hGrowth:=WienerGalerkinStoppedGrowth.actual_closed_growth ε N hT.le hC
    (fun t ht=>(hγ N t (ht₀ t ht)).1) hS (fun t ht=>hDV _ (hphys t ht))
    (fun t ht=>hdiv _ (hphys t ht)) (fun t ht=>hcurl _ (hphys t ht)) hR hA0 hη hηR
    (fun t ht=>hballs _ (hcenter t ht))
    (fun t ht x hx=>hA _ (hphys t ht) x (hballs _ (hcenter t ht) (sphere_subset_closedBall hx)))
    hv.le (fun t ht=>⟨(half_pos hκ).le.trans (hStrip t ht).1,(hStrip t ht).2.trans hκmax⟩)
    hStop64 hAbs hBudget
  refine ⟨γ N,hγ₀ N,(hγC N).mono (by
    intro t ht
    constructor <;> linarith only [ht.1,ht.2,hTT]),?_⟩
  intro t ht
  have hm:=WienerChartRadiusCompatibility.norm_radius_le
    ((half_pos hκ).le.trans (hStrip t ht).1) (lift (κ-v*t) N ((γ N t:State N).2:E))
  rw [restriction_lift,projection_eq_of_range] at hm
  refine ⟨(hγ N t (ht₀ t ht)).1,hm.trans_lt (hGrowth.2 t ht).2,
    (hγ N t (ht₀ t ht)).2.2.1,?_,(hGrowth.2 t ht).2⟩
  exact (hGrowth.2 t ht).1.trans (by linarith only [hi])

end EulerLean.Patch.WienerGalerkinSmallThresholdProducer
