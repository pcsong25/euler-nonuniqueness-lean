/-
Continuity of the true Banach derivative for nonzero-initial Galerkin
limits at arbitrary positive analytic radii. Actual closed finite C1 ODE
jets identify continuous finite vector fields. The derived nonlinear
mode limit, genuine radius-tail control and true uniform derivative
convergence then identify ANY selected derivative Q with the continuous
limit. No derivative continuity or nonlinear convergence is assumed.
This is the parameterized nonzero-initial application of the certified
public continuous_limit_field theorem, with no private adaptation.
-/
import EulerLean.Patch.WienerGalerkinDerivativeContinuity
import EulerLean.Patch.WienerGalerkinInitialBanachDynamics

noncomputable section
namespace EulerLean.Patch.WienerGalerkinInitialDerivativeContinuity
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerFiniteHighBand
open WienerCoupledGalerkin WienerRealGalerkinState WienerFiniteRadiusLift WienerFiniteRadiusLinear
open WienerGalerkinLimitGeometry WienerGalerkinActualRhsLimit WienerGalerkinTimeDynamics WienerTimeCompactness
open WienerRadiusRestriction WienerGalerkinDerivativeContinuity
open scoped Topology BoundedContinuousFunction
local notation "E" => Space ℤ

theorem actual_continuous_derivative {ρ σ κ T P : ℝ} (hρ:0<ρ) (hρq:ρ≤1/4)
    (hrs:ρ<σ) (hκ:0<κ) (hT : 0<T)
    (g₀:E) (hReal:WienerReality.reality g₀=g₀) (hHigh:WienerProjections.low g₀=0) (ε : ℝ)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η : ℝ} (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈closedBall b r,closedBall c R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) (hTP : η^2*T≤P)
    (γ : (N:ℕ) → ℝ → states N)
    (hinit : ∀ N,γ N 0=WienerGalerkinInitialCurve.initialState N b
      (radiusOperator hκ.le 1 g₀)
      (WienerChartRadiusCompatibility.preserves_reality hκ.le g₀ hReal))
    (hdata : ∀ N t,t∈Icc (0:ℝ) T → ‖((γ N t:State N).2:E)‖≤1/64 ∧ ‖(γ N t:State N).1-b‖≤r)
    (hC : ∀ N,ContDiffOn ℝ 1 (γ N) (Icc (0:ℝ) T))
    (hγ : ∀ N t,t∈Icc (0:ℝ) T → HasDerivAt (γ N)
      (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ N t)) t)
    (hmargin : ∀ N t,t∈Icc (0:ℝ) T → ‖lift ρ N ((γ N t:State N).2:E)‖≤1/1024)
    (z : Time T →ᵇ E) (c : Time T →ᵇ Plane) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hshape : TendstoUniformly (lifted hrs γ φ) z atTop)
    (hcenter : TendstoUniformly (fun n (t:Time T) => (γ (φ n) t:State (φ n)).1) c atTop)
    (Q : Time T → E) (hQ : ∀ t,coefficients (weight (ρ/4) 1) (Q t)=fun m =>
      modeField hρ.le η ε V z c m t) : Continuous Q := by
  have htime (t : Time T) : η^2*(t:ℝ)∈Icc (0:ℝ) P :=
    ⟨mul_nonneg (sq_nonneg η) t.property.1,(mul_le_mul_of_nonneg_left t.property.2 (sq_nonneg η)).trans hTP⟩
  have hball (N : ℕ) (t : Time T) : closedBall (γ N t:State N).1 R⊆S :=
    hballs _ (mem_closedBall_iff_norm.mpr (hdata N t t.property).2)
  let D (n : ℕ) (t : Time T) := stateOperator (ρ/2) (φ n)
    (realField (by norm_num : (0:ℝ)≤0) η ε V (φ n) t (γ (φ n) t))
  let C := (513*|ε|+2000*A*η^2)*WienerDerivativeGain.gainConstant (ρ/2) ρ*(1/1024)+2000*A*η^2
  have hbound (n : ℕ) (t : Time T) : ‖D n t‖≤C :=
    WienerGalerkinFixedRadiusRate.field_bound (by positivity : 0≤ρ/2)
      (by linarith : ρ/2≤1/4) (by linarith : ρ/2<ρ)
      (φ n) (γ (φ n) t) η ε t V (by norm_num) (hmargin (φ n) t t.property) hS
      (hDV _ (htime t)) (hdiv _ (htime t)) (hcurl _ (htime t)) hR hA0 (hball _ t)
      (fun x hx => hA _ (htime t) x (hball _ t (sphere_subset_closedBall hx))) hη hηR
  have hRhs := WienerGalerkinInitialTimeDynamics.actual_rhs_convergence hρ.le hrs
    hT.le hκ g₀ hReal hHigh ε hS hconv hDV hdiv hcurl hR hA0 hballs hA hη hηR hTP γ hinit hdata z c φ hφ hshape hcenter
  apply continuous_limit_field hT (show ρ/4<ρ/2 from div_lt_div_of_pos_left hρ (by norm_num) (by norm_num)) γ φ hC hγ hbound (Q:=Q) (hQ:=hQ)
  intro m
  have he (n : ℕ) (t : Time T) := congrFun
    (WienerGalerkinBanachDynamics.field_coefficients (ρ/2) η ε t (γ (φ n) t)
      (hdata (φ n) t t.property).1 (hDV _ (htime t)).continuousOn (hball _ t) hη hηR) m
  simpa only [D,he] using hRhs.1 m


end EulerLean.Patch.WienerGalerkinInitialDerivativeContinuity
