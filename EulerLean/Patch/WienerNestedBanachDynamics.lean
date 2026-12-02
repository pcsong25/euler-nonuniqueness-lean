/-
True Banach C1 derivative at ANY strict nested target analytic radius.
An actual finite-family margin at sigma and genuine common order-two
shape convergence at rho are given intermediate certificates. For every
0<a<rho<sigma, the actual original ODE bounds derivatives at the arbitrary
middle delta=(a+sigma)/2. Derived nonlinear mode convergence and genuine
strict-gap derivative tails precede primary Banach derivative passage.
Actual finite closed C1 curves then give continuity of that SAME Q.
No fixed-fraction loss, larger strip, derivative/right-side/continuity
oracle or desired contour PDE is assumed, source PDF86--87.
-/
import EulerLean.Patch.WienerGalerkinInitialBanachDynamics
import EulerLean.Patch.WienerGalerkinDerivativeContinuity

noncomputable section
namespace EulerLean.Patch.WienerNestedBanachDynamics
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerFiniteHighBand
open WienerCoupledGalerkin WienerRealGalerkinState WienerFiniteRadiusLift WienerFiniteRadiusLinear
open WienerGalerkinLimitGeometry WienerGalerkinActualRhsLimit WienerGalerkinTimeDynamics WienerTimeCompactness
open WienerRadiusRestriction WienerGalerkinBanachDynamics
open scoped Topology BoundedContinuousFunction
local notation "E" => Space ℤ

theorem actual_c1_derivative {a ρ σ κ T P : ℝ} (ha:0<a) (har:a<ρ)
    (hrs:ρ<σ) (hσq:σ≤1/4) (hκ:0<κ) (hT : 0<T)
    (g₀:E) (hReal:WienerReality.reality g₀=g₀) (hHigh:WienerProjections.low g₀=0) (ε : ℝ)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η : ℝ} (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈closedBall b r,closedBall c R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) (hTP : η^2*T≤P)
    (γ : (N : ℕ) → ℝ → states N)
    (hinit : ∀ N,γ N 0=WienerGalerkinInitialCurve.initialState N b
      (radiusOperator hκ.le 1 g₀)
      (WienerChartRadiusCompatibility.preserves_reality hκ.le g₀ hReal))
    (hdata : ∀ N t,t∈Icc (0:ℝ) T → ‖((γ N t:State N).2:E)‖≤1/64 ∧ ‖(γ N t:State N).1-b‖≤r)
    (hC : ∀ N,ContDiffOn ℝ 1 (γ N) (Icc (0:ℝ) T))
    (hγ : ∀ N t,t∈Icc (0:ℝ) T → HasDerivAt (γ N)
      (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ N t)) t)
    (hmargin : ∀ N t,t∈Icc (0:ℝ) T → ‖lift σ N ((γ N t:State N).2:E)‖≤1/1024)
    (z : Time T →ᵇ E) (c : Time T →ᵇ Plane) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hshape : TendstoUniformly (lifted hrs γ φ) z atTop)
    (hcenter : TendstoUniformly (fun n (t:Time T) => (γ (φ n) t:State (φ n)).1) c atTop) :
    ∃ Q : Time T → E,Continuous Q ∧
      (∀ t,coefficients (weight a 1) (Q t)=fun m =>
        modeField (ha.trans har).le η ε V z c m t) ∧
      ∀ t (ht : t∈Ioo (0:ℝ) T),HasDerivAt (extension hT.le (fun s:Time T =>
        radiusOperator har.le 1 (WienerOrderRestriction.operator ρ 1 (z s))))
        (Q ⟨t,Ioo_subset_Icc_self ht⟩) t := by
  let δ:ℝ:=(a+σ)/2
  have had:a<δ:=by dsimp only [δ];linarith
  have hds:δ<σ:=by dsimp only [δ];linarith
  have hδ:0<δ:=ha.trans had
  have htime (t : Time T) : η^2*(t:ℝ)∈Icc (0:ℝ) P :=
    ⟨mul_nonneg (sq_nonneg η) t.property.1,(mul_le_mul_of_nonneg_left t.property.2 (sq_nonneg η)).trans hTP⟩
  have hball (N : ℕ) (t : Time T) : closedBall (γ N t:State N).1 R⊆S :=
    hballs _ (mem_closedBall_iff_norm.mpr (hdata N t t.property).2)
  let D (ρ : ℝ) (n : ℕ) (t : ℝ) : E := stateOperator ρ (φ n)
    (realField (by norm_num : (0:ℝ)≤0) η ε V (φ n) t (γ (φ n) t))
  let C := (513*|ε|+2000*A*η^2)*WienerDerivativeGain.gainConstant δ σ*(1/1024)+2000*A*η^2
  have hbound (n : ℕ) (t : Time T) : ‖D δ n t‖≤C :=
    WienerGalerkinFixedRadiusRate.field_bound hδ.le
      (hds.le.trans hσq) hds
      (φ n) (γ (φ n) t) η ε t V (by norm_num) (hmargin (φ n) t t.property) hS
      (hDV _ (htime t)) (hdiv _ (htime t)) (hcurl _ (htime t)) hR hA0 (hball _ t)
      (fun x hx => hA _ (htime t) x (hball _ t (sphere_subset_closedBall hx))) hη hηR
  have hRhs := WienerGalerkinInitialTimeDynamics.actual_rhs_convergence (ha.trans har).le hrs
    hT.le hκ g₀ hReal hHigh ε hS hconv hDV hdiv hcurl hR hA0 hballs hA hη hηR hTP γ hinit hdata z c φ hφ hshape hcenter
  have hcoeff (m : ℤ) : TendstoUniformly (fun n (t:Time T) => coefficients (weight δ 1) (D δ n t) m)
      (fun t => modeField (ha.trans har).le η ε V z c m t) atTop := by
    have he (n : ℕ) (t : Time T) := congrFun (field_coefficients δ η ε t (γ (φ n) t)
      (hdata (φ n) t t.property).1 (hDV _ (htime t)).continuousOn (hball _ t) hη hηR) m
    simpa only [D,he] using hRhs.1 m
  obtain ⟨H,hH,hdu⟩ := WienerUniformRadiusLimit.uniform_restriction
    had 1 hbound hcoeff
  let Q (t : Time T) := radiusOperator had.le 1 (H t)
  have hQ (t : Time T) : coefficients (weight a 1) (Q t)=
      fun m => modeField (ha.trans har).le η ε V z c m t := by
    rw [physical_coefficients_radiusOperator]
    exact (hH t).1
  have hD (n : ℕ) (t : ℝ) :
      radiusOperator had.le 1 (D δ n t)=D a n t := by
    simp only [D,stateOperator_eq,radius_lift]
  have hdu' : TendstoUniformly (fun n (t:Time T) => D a n t) Q atTop := by
    simpa only [hD] using hdu
  let L (s : Time T) := radiusOperator har.le 1
    (WienerOrderRestriction.operator ρ 1 (z s))
  have hlu := (radiusOperator har.le 1).uniformContinuous.comp_tendstoUniformly
    ((WienerOrderRestriction.operator ρ 1).uniformContinuous.comp_tendstoUniformly hshape)
  have hlift (n : ℕ) (s : Time T) : radiusOperator har.le 1
      (WienerOrderRestriction.operator ρ 1 (lifted hrs γ φ n s))=
      lift a (φ n) ((γ (φ n) s:State (φ n)).2:E) := by
    dsimp only [lifted]
    rw [WienerOrderRestriction.gain_lift,radius_lift]
  have hfun : TendstoUniformly (fun n (s:Time T) => lift a (φ n) ((γ (φ n) s:State (φ n)).2:E)) L atTop := by
    simpa only [Function.comp_def,hlift] using hlu
  have hQc:Continuous Q:=WienerGalerkinDerivativeContinuity.continuous_limit_field
    hT had γ φ hC hγ hbound hcoeff Q hQ
  refine ⟨Q,hQc,hQ,?_⟩
  intro t ht
  let F (n : ℕ) (s : ℝ) := lift a (φ n) ((γ (φ n) s:State (φ n)).2:E)
  have hd (n : ℕ) (s : ℝ) (hs : s∈Ioo (0:ℝ) T) : HasDerivAt (F n) (D a n s) s :=
    hasDerivAt_path a (hγ (φ n) s (Ioo_subset_Icc_self hs))
  have hder := (uniform_on_extension hT.le (f:=D a) hdu').mono Ioo_subset_Icc_self
  have hf (s : ℝ) (hs : s∈Ioo (0:ℝ) T) : Tendsto (fun n => F n s) atTop (𝓝 (extension hT.le L s)) := by
    simpa only [extension_eq hT.le _ (Ioo_subset_Icc_self hs)] using hfun.tendsto_at ⟨s,Ioo_subset_Icc_self hs⟩
  have hh := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hder (Eventually.of_forall hd) hf ht
  simpa only [extension_eq hT.le _ (Ioo_subset_Icc_self ht)] using hh



end EulerLean.Patch.WienerNestedBanachDynamics
