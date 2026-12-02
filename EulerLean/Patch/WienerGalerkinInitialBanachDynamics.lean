/-
True Banach-valued differentiation of a nonzero-initial common Galerkin
limit at arbitrary nested analytic radii, source PDF86--87. The actual
original finite jets and a genuine finite-family margin bound derivatives
at rho/2. Derived nonlinear physical-mode convergence and certified
exponential tails give STRONG uniform derivative convergence at rho/4
BEFORE primary derivative-limit calculus. The same limit is reweighted
by actual CLMs; no new curve, initial strip or coefficient oracle is used.
The nonzero initial geometry comes from actual projection convergence.
The margin is an honest intermediate finite-family certificate, supplied
by InitialAnalyticMargin from genuine initial norms; no desired Banach
derivative, endpoint jet, contour transport or continuation is assumed.
-/
import EulerLean.Patch.WienerGalerkinBanachDynamics
import EulerLean.Patch.WienerGalerkinInitialTimeDynamics

noncomputable section
namespace EulerLean.Patch.WienerGalerkinInitialBanachDynamics
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerFiniteHighBand
open WienerCoupledGalerkin WienerRealGalerkinState WienerFiniteRadiusLift WienerFiniteRadiusLinear
open WienerGalerkinLimitGeometry WienerGalerkinActualRhsLimit WienerGalerkinTimeDynamics WienerTimeCompactness
open WienerRadiusRestriction WienerGalerkinBanachDynamics
open scoped Topology BoundedContinuousFunction
local notation "E" => Space ℤ

theorem actual_banach_derivative {ρ σ κ T P : ℝ} (hρ:0<ρ) (hρq:ρ≤1/4)
    (hrs:ρ<σ) (hκ:0<κ) (hT : 0≤T)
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
    (hγ : ∀ N t,t∈Icc (0:ℝ) T → HasDerivAt (γ N)
      (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ N t)) t)
    (hmargin : ∀ N t,t∈Icc (0:ℝ) T → ‖lift ρ N ((γ N t:State N).2:E)‖≤1/1024)
    (z : Time T →ᵇ E) (c : Time T →ᵇ Plane) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hshape : TendstoUniformly (lifted hrs γ φ) z atTop)
    (hcenter : TendstoUniformly (fun n (t:Time T) => (γ (φ n) t:State (φ n)).1) c atTop) :
    ∃ Q : Time T → E,
      (∀ t,coefficients (weight (ρ/4) 1) (Q t)=fun m =>
        modeField hρ.le η ε V z c m t) ∧
      ∀ t (ht : t∈Ioo (0:ℝ) T),HasDerivAt (extension hT (fun s:Time T =>
        radiusOperator (show ρ/4≤ρ from div_le_self hρ.le (by norm_num)) 1 (WienerOrderRestriction.operator ρ 1 (z s))))
        (Q ⟨t,Ioo_subset_Icc_self ht⟩) t := by
  have htime (t : Time T) : η^2*(t:ℝ)∈Icc (0:ℝ) P :=
    ⟨mul_nonneg (sq_nonneg η) t.property.1,(mul_le_mul_of_nonneg_left t.property.2 (sq_nonneg η)).trans hTP⟩
  have hball (N : ℕ) (t : Time T) : closedBall (γ N t:State N).1 R⊆S :=
    hballs _ (mem_closedBall_iff_norm.mpr (hdata N t t.property).2)
  let D (ρ : ℝ) (n : ℕ) (t : ℝ) : E := stateOperator ρ (φ n)
    (realField (by norm_num : (0:ℝ)≤0) η ε V (φ n) t (γ (φ n) t))
  let C := (513*|ε|+2000*A*η^2)*WienerDerivativeGain.gainConstant (ρ/2) ρ*(1/1024)+2000*A*η^2
  have hbound (n : ℕ) (t : Time T) : ‖D (ρ/2) n t‖≤C :=
    WienerGalerkinFixedRadiusRate.field_bound (by positivity : 0≤ρ/2)
      (by linarith : ρ/2≤1/4) (by linarith : ρ/2<ρ)
      (φ n) (γ (φ n) t) η ε t V (by norm_num) (hmargin (φ n) t t.property) hS
      (hDV _ (htime t)) (hdiv _ (htime t)) (hcurl _ (htime t)) hR hA0 (hball _ t)
      (fun x hx => hA _ (htime t) x (hball _ t (sphere_subset_closedBall hx))) hη hηR
  have hRhs := WienerGalerkinInitialTimeDynamics.actual_rhs_convergence hρ.le hrs
    hT hκ g₀ hReal hHigh ε hS hconv hDV hdiv hcurl hR hA0 hballs hA hη hηR hTP γ hinit hdata z c φ hφ hshape hcenter
  have hcoeff (m : ℤ) : TendstoUniformly (fun n (t:Time T) => coefficients (weight (ρ/2) 1) (D (ρ/2) n t) m)
      (fun t => modeField hρ.le η ε V z c m t) atTop := by
    have he (n : ℕ) (t : Time T) := congrFun (field_coefficients (ρ/2) η ε t (γ (φ n) t)
      (hdata (φ n) t t.property).1 (hDV _ (htime t)).continuousOn (hball _ t) hη hηR) m
    simpa only [D,he] using hRhs.1 m
  obtain ⟨H,hH,hdu⟩ := WienerUniformRadiusLimit.uniform_restriction
    (show ρ/4<ρ/2 from div_lt_div_of_pos_left hρ (by norm_num) (by norm_num)) 1 hbound hcoeff
  let Q (t : Time T) := radiusOperator (show ρ/4≤ρ/2 from (div_lt_div_of_pos_left hρ (by norm_num) (by norm_num)).le) 1 (H t)
  have hQ (t : Time T) : coefficients (weight (ρ/4) 1) (Q t)=
      fun m => modeField hρ.le η ε V z c m t := by
    rw [physical_coefficients_radiusOperator]
    exact (hH t).1
  have hD (n : ℕ) (t : ℝ) :
      radiusOperator (show ρ/4≤ρ/2 from (div_lt_div_of_pos_left hρ (by norm_num) (by norm_num)).le) 1 (D (ρ/2) n t)=D (ρ/4) n t := by
    simp only [D,stateOperator_eq,radius_lift]
  have hdu' : TendstoUniformly (fun n (t:Time T) => D (ρ/4) n t) Q atTop := by
    simpa only [hD] using hdu
  let L (s : Time T) := radiusOperator (show ρ/4≤ρ from div_le_self hρ.le (by norm_num)) 1
    (WienerOrderRestriction.operator ρ 1 (z s))
  have hlu := (radiusOperator (show ρ/4≤ρ from div_le_self hρ.le (by norm_num)) 1).uniformContinuous.comp_tendstoUniformly
    ((WienerOrderRestriction.operator ρ 1).uniformContinuous.comp_tendstoUniformly hshape)
  have hlift (n : ℕ) (s : Time T) : radiusOperator (show ρ/4≤ρ from div_le_self hρ.le (by norm_num)) 1
      (WienerOrderRestriction.operator ρ 1 (lifted hrs γ φ n s))=
      lift (ρ/4) (φ n) ((γ (φ n) s:State (φ n)).2:E) := by
    dsimp only [lifted]
    rw [WienerOrderRestriction.gain_lift,radius_lift]
  have hfun : TendstoUniformly (fun n (s:Time T) => lift (ρ/4) (φ n) ((γ (φ n) s:State (φ n)).2:E)) L atTop := by
    simpa only [Function.comp_def,hlift] using hlu
  refine ⟨Q,hQ,?_⟩
  intro t ht
  let F (n : ℕ) (s : ℝ) := lift (ρ/4) (φ n) ((γ (φ n) s:State (φ n)).2:E)
  have hd (n : ℕ) (s : ℝ) (hs : s∈Ioo (0:ℝ) T) : HasDerivAt (F n) (D (ρ/4) n s) s :=
    hasDerivAt_path (ρ/4) (hγ (φ n) s (Ioo_subset_Icc_self hs))
  have hder := (uniform_on_extension hT (f:=D (ρ/4)) hdu').mono Ioo_subset_Icc_self
  have hf (s : ℝ) (hs : s∈Ioo (0:ℝ) T) : Tendsto (fun n => F n s) atTop (𝓝 (extension hT L s)) := by
    simpa only [extension_eq hT _ (Ioo_subset_Icc_self hs)] using hfun.tendsto_at ⟨s,Ioo_subset_Icc_self hs⟩
  have hh := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hder (Eventually.of_forall hd) hf ht
  simpa only [extension_eq hT _ (Ioo_subset_Icc_self ht)] using hh


end EulerLean.Patch.WienerGalerkinInitialBanachDynamics
