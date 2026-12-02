/-
Continuity of the actual Banach derivative of the SAME Galerkin limit.
The finite original C1 curves identify the actual vector fields with
their genuine closed-interval derivatives, including the endpoints.
Their strong derivative limit is continuous by the primary uniform-limit
theorem. Coefficient injectivity identifies it with the already selected
derivative Q. The final theorem derives all norm and coefficient-limit
inputs from the actual source ODE/margin and the proved nonlinear limit;
it assumes no continuous derivative or stronger limit equation.
-/
import EulerLean.Patch.WienerCoefficientContinuity

noncomputable section
namespace EulerLean.Patch.WienerGalerkinDerivativeContinuity
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerFiniteHighBand
open WienerCoupledGalerkin WienerRealGalerkinState WienerFiniteRadiusLift WienerFiniteRadiusLinear
open WienerGalerkinLimitGeometry WienerGalerkinActualRhsLimit WienerGalerkinTimeDynamics WienerTimeCompactness
open WienerRadiusRestriction
open scoped Topology BoundedContinuousFunction
local notation "E" => Space ℤ

theorem continuous_actual_field {T η ε : ℝ} (hT : 0<T) {V : ℝ → Plane → Plane} {N : ℕ}
    {γ : ℝ → states N} (hC : ContDiffOn ℝ 1 γ (Icc (0:ℝ) T))
    (hγ : ∀ t,t∈Icc (0:ℝ) T → HasDerivAt γ
      (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t) :
    Continuous (fun t:Time T => realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) := by
  have hu := uniqueDiffOn_Icc hT
  have hc := hC.continuousOn_derivWithin hu (by simp)
  have he (t : Time T) : derivWithin γ (Icc (0:ℝ) T) t=
      realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t) := by
    have hh := @HasDerivAt.hasDerivWithinAt ℝ _ (states N) (states N).normedAddCommGroup
      (states N).normedSpace γ (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t
      (Icc (0:ℝ) T) (hγ t t.property)
    exact @HasDerivWithinAt.derivWithin ℝ _ (states N) (states N).normedAddCommGroup
      (states N).normedSpace γ (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t
      (Icc (0:ℝ) T) hh (hu t t.property)
  exact (continuousOn_iff_continuous_domRestrict.mp hc).congr he

theorem continuous_limit_field {T η ε ρ σ M : ℝ} (hT : 0<T) (hrs : ρ<σ)
    {V : ℝ → Plane → Plane} (γ : (N:ℕ) → ℝ → states N) (φ : ℕ → ℕ)
    (hC : ∀ N,ContDiffOn ℝ 1 (γ N) (Icc (0:ℝ) T))
    (hγ : ∀ N t,t∈Icc (0:ℝ) T → HasDerivAt (γ N)
      (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ N t)) t)
    (hM : ∀ n (t:Time T),‖stateOperator σ (φ n)
      (realField (by norm_num : (0:ℝ)≤0) η ε V (φ n) t (γ (φ n) t))‖≤M)
    {f : Time T → ℤ → ℂ}
    (hc : ∀ m,TendstoUniformly (fun n (t:Time T) => coefficients (weight σ 1)
      (stateOperator σ (φ n) (realField (by norm_num : (0:ℝ)≤0) η ε V (φ n) t (γ (φ n) t))) m)
      (fun t => f t m) atTop)
    (Q : Time T → E) (hQ : ∀ t,coefficients (weight ρ 1) (Q t)=f t) : Continuous Q := by
  obtain ⟨H,hH,hu⟩ := WienerUniformRadiusLimit.uniform_restriction hrs 1 hM hc
  have he (t : Time T) : radiusOperator hrs.le 1 (H t)=Q t := by
    apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
    rw [physical_coefficients_radiusOperator,(hH t).1,hQ]
  have hu' : TendstoUniformly (fun n (t:Time T) => radiusOperator hrs.le 1
      (stateOperator σ (φ n) (realField (by norm_num : (0:ℝ)≤0) η ε V (φ n) t (γ (φ n) t)))) Q atTop := by
    simpa only [he] using hu
  apply hu'.continuous
  apply Eventually.frequently (Eventually.of_forall (fun n => ?_))
  exact (radiusOperator hrs.le 1).continuous.comp
    ((stateOperator σ (φ n)).continuous.comp (continuous_actual_field hT (hC (φ n)) (hγ (φ n))))

theorem actual_continuous_derivative {T P : ℝ} (hT : 0<T) (ε : ℝ)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η : ℝ} (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈closedBall b r,closedBall c R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) (hTP : η^2*T≤P)
    (γ : (N:ℕ) → ℝ → states N)
    (hzero : ∀ N,γ N 0=WienerGalerkinDiskState.diskState N b)
    (hdata : ∀ N t,t∈Icc (0:ℝ) T → ‖((γ N t:State N).2:E)‖≤1/64 ∧ ‖(γ N t:State N).1-b‖≤r)
    (hC : ∀ N,ContDiffOn ℝ 1 (γ N) (Icc (0:ℝ) T))
    (hγ : ∀ N t,t∈Icc (0:ℝ) T → HasDerivAt (γ N)
      (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ N t)) t)
    (hmargin : ∀ N t,t∈Icc (0:ℝ) T → ‖lift (1/64) N ((γ N t:State N).2:E)‖≤1/1024)
    (z : Time T →ᵇ E) (c : Time T →ᵇ Plane) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hshape : TendstoUniformly (lifted (by norm_num : (1/64:ℝ)<1/32) γ φ) z atTop)
    (hcenter : TendstoUniformly (fun n (t:Time T) => (γ (φ n) t:State (φ n)).1) c atTop)
    (Q : Time T → E) (hQ : ∀ t,coefficients (weight (1/256) 1) (Q t)=fun m =>
      modeField (by norm_num : (0:ℝ)≤1/64) η ε V z c m t) : Continuous Q := by
  have htime (t : Time T) : η^2*(t:ℝ)∈Icc (0:ℝ) P :=
    ⟨mul_nonneg (sq_nonneg η) t.property.1,(mul_le_mul_of_nonneg_left t.property.2 (sq_nonneg η)).trans hTP⟩
  have hball (N : ℕ) (t : Time T) : closedBall (γ N t:State N).1 R⊆S :=
    hballs _ (mem_closedBall_iff_norm.mpr (hdata N t t.property).2)
  let D (n : ℕ) (t : Time T) := stateOperator (1/128) (φ n)
    (realField (by norm_num : (0:ℝ)≤0) η ε V (φ n) t (γ (φ n) t))
  let C := (513*|ε|+2000*A*η^2)*WienerDerivativeGain.gainConstant (1/128) (1/64)*(1/1024)+2000*A*η^2
  have hbound (n : ℕ) (t : Time T) : ‖D n t‖≤C :=
    WienerGalerkinFixedRadiusRate.field_bound (by norm_num) (by norm_num) (by norm_num)
      (φ n) (γ (φ n) t) η ε t V (by norm_num) (hmargin (φ n) t t.property) hS
      (hDV _ (htime t)) (hdiv _ (htime t)) (hcurl _ (htime t)) hR hA0 (hball _ t)
      (fun x hx => hA _ (htime t) x (hball _ t (sphere_subset_closedBall hx))) hη hηR
  have hRhs := actual_rhs_convergence (by norm_num : (0:ℝ)≤1/64) (by norm_num : (1/64:ℝ)<1/32)
    hT.le ε hS hconv hDV hdiv hcurl hR hA0 hballs hA hη hηR hTP γ hzero hdata z c φ hφ hshape hcenter
  apply continuous_limit_field hT (by norm_num : (1/256:ℝ)<1/128) γ φ hC hγ hbound (Q:=Q) (hQ:=hQ)
  intro m
  have he (n : ℕ) (t : Time T) := congrFun
    (WienerGalerkinBanachDynamics.field_coefficients (1/128) η ε t (γ (φ n) t)
      (hdata (φ n) t t.property).1 (hDV _ (htime t)).continuousOn (hball _ t) hη hηR) m
  simpa only [D,he] using hRhs.1 m

end EulerLean.Patch.WienerGalerkinDerivativeContinuity
