import EulerLean.Patch.WienerUniformRestartHorizon
import EulerLean.Patch.WienerSmallThresholdFamilyCompactness

/-!
# Same common limit at the explicit uniform finite horizon

The exact finite horizon is preserved through the genuine common
shape/centroid extraction. In particular there is no unrecorded graph-
dependent lifespan shrink. Actual centroid convergence also gives the
closed confinement bound for the same limiting center.
-/

noncomputable section
namespace EulerLean.Patch.WienerUniformRestartCommon
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerCoupledGalerkin WienerRealGalerkinState
open WienerGalerkinDiskState WienerFiniteRadiusLift WienerFiniteRadiusLinear WienerTimeCompactness
open scoped Topology NNReal BoundedContinuousFunction
local notation "E"=>Space ℤ

theorem exists_common_subsequence (ε:ℝ) {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4)
    (g₀:E) (hReal:WienerReality.reality g₀=g₀) (hHigh:WienerProjections.low g₀=0) {P:ℝ} (hP:0<P)
    {S:Set Plane} (hS:IsOpen S) (hconv:Convex ℝ S) {V:ℝ→Plane→Plane}
    (hV:ContinuousOn (Function.uncurry V) (Icc 0 P ×ˢ S))
    (hDV:∀t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv:∀t∈Icc 0 P,∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl:∀t∈Icc 0 P,∀x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b:Plane} {r R A η U eStop:ℝ} (hr:0<r) (hR:0<R) (hA0:0≤A)
    (hballs:∀c∈closedBall b r,closedBall c R⊆S)
    (hA:∀t∈Icc 0 P,∀x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hU0:0≤U) (hU:∀t∈Icc 0 P,∀c∈closedBall b r,‖V t c‖≤U)
    (hη:0<η) (hηR:η≤R/4) (hStop0:0<eStop)
    (hStopCap:eStop≤min (r/8) (1/1024:ℝ)) (hInitial:‖g₀‖≤eStop/8):
    let T:=WienerUniformRestartHorizon.slowHorizon ε κ P r A η U eStop
    let v:=WienerUniformRestartHorizon.slowSpeed ε A η eStop
    ∃(hT:0<T),η^2*T≤P ∧ 0<v ∧
      (∀t∈Icc (0:ℝ) T,κ/2≤κ-v*t ∧ κ-v*t≤κ) ∧ ∃γ:(N:ℕ)→ℝ→states N,
      (∀N,γ N 0=WienerGalerkinInitialCurve.initialState N b
          (WienerRadiusRestriction.radiusOperator hκ.le 1 g₀)
          (WienerChartRadiusCompatibility.preserves_reality hκ.le g₀ hReal) ∧
        ContDiffOn ℝ 1 (γ N) (Icc (0:ℝ) T) ∧
        ∀t∈Icc (0:ℝ) T,
          HasDerivAt (γ N) (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ N t)) t ∧
          ‖((γ N t:State N).2:E)‖<eStop ∧ ‖(γ N t:State N).1-b‖<r ∧
          ‖lift (κ-v*t) N ((γ N t:State N).2:E)‖≤‖g₀‖+2000*A*η^2*t ∧
          ‖lift (κ-v*t) N ((γ N t:State N).2:E)‖<eStop) ∧
    ∃z:Time T→ᵇ E,∃c:Time T→ᵇ Plane,∃φ:ℕ→ℕ,StrictMono φ ∧
      (∀t,Summable (fun m=>weight (κ/8) 2 m*‖coefficients (weight (κ/8) 2) (z t) m‖) ∧
        wienerNorm (κ/8) 2 (coefficients (weight (κ/8) 2) (z t))=‖z t‖) ∧
      (∀m,TendstoUniformly (fun n (t:Time T)=>coefficients (weight 0 1)
        ((γ (φ n) t:State (φ n)).2:E) m) (fun t=>coefficients (weight (κ/8) 2) (z t) m) atTop) ∧
      TendstoUniformly (fun n (t:Time T)=>WienerDerivativeGain.operator
        (show κ/8<κ/4 from div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)) 1
        (lift (κ/4) (φ n) ((γ (φ n) t:State (φ n)).2:E))) z atTop ∧
      TendstoUniformly (fun n (t:Time T)=>(γ (φ n) t:State (φ n)).1) c atTop ∧
      Continuous (fun t:Time T=>WienerGalerkinLimitGeometry.toBase
        (show 0≤κ/8 from div_nonneg hκ.le (by norm_num)) (z t)) ∧
      (∀t,WienerReality.reality (WienerGalerkinLimitGeometry.toBase
          (show 0≤κ/8 from div_nonneg hκ.le (by norm_num)) (z t))=
          WienerGalerkinLimitGeometry.toBase (show 0≤κ/8 from div_nonneg hκ.le (by norm_num)) (z t) ∧
        WienerProjections.low (WienerGalerkinLimitGeometry.toBase
          (show 0≤κ/8 from div_nonneg hκ.le (by norm_num)) (z t))=0 ∧
        ‖WienerGalerkinLimitGeometry.toBase (show 0≤κ/8 from div_nonneg hκ.le (by norm_num)) (z t)‖≤eStop) ∧
      WienerGalerkinLimitGeometry.toBase (show 0≤κ/8 from div_nonneg hκ.le (by norm_num))
        (z ⟨0,le_rfl,hT.le⟩)=WienerRadiusRestriction.radiusOperator hκ.le 1 g₀ ∧ c ⟨0,le_rfl,hT.le⟩=b ∧ (∀t:Time T,‖c t-b‖≤r):=by
  let T:=WienerUniformRestartHorizon.slowHorizon ε κ P r A η U eStop
  let v:=WienerUniformRestartHorizon.slowSpeed ε A η eStop
  obtain ⟨hT,hTP,hv,hStrip,hCurves⟩:=
    WienerUniformRestartHorizon.slow_curves ε hκ hκmax g₀ hReal hP
      hS hconv hV hDV hdiv hcurl hr hR hA0 hballs hA hU0 hU hη hηR hStop0 hStopCap hInitial
  choose γ hγ₀ hγC hγ using hCurves
  have hStop64:eStop≤1/64:=hStopCap.trans ((min_le_right _ _).trans (by norm_num))
  have hC (N:ℕ):ContDiffOn ℝ 1 (γ N) (Icc (0:ℝ) T):=(hγC N).mono (by
    intro t ht
    constructor <;> linarith only [ht.1,ht.2])
  have hCap (N:ℕ) (t:ℝ) (ht:t∈Icc (0:ℝ) T):‖lift (κ/2) N ((γ N t:State N).2:E)‖≤eStop:=
    ((norm_lift_mono (hStrip t ht).1 N _).trans_lt (hγ N t ht).2.2.2.2).le
  have hCommon:=WienerSmallThresholdFamilyCompactness.exists_common_subsequence hκ hκmax hT.le
    hStop0.le hStop64 ε g₀ hReal hHigh hS hconv hV hDV hdiv hcurl hR hA0 hballs hA hη hηR hTP
    γ hγ₀ (fun N t ht=>⟨(hγ N t ht).1,(hγ N t ht).2.2.1⟩) hCap
  obtain ⟨z,c,φ,hφ,hSum,hCoeff,hUniform,hCenter,hBaseC,hBaseProps,hBase0,hc0⟩:=hCommon
  refine ⟨hT,hTP,hv,hStrip,γ,(fun N=>⟨hγ₀ N,hC N,hγ N⟩),
    z,c,φ,hφ,hSum,hCoeff,hUniform,hCenter,hBaseC,hBaseProps,hBase0,hc0,?_⟩
  intro t
  have hh:=((hCenter.tendsto_at t).sub_const b).norm
  exact le_of_tendsto hh (Eventually.of_forall (fun n=>(hγ (φ n) t t.property).2.2.1.le))

end EulerLean.Patch.WienerUniformRestartCommon
