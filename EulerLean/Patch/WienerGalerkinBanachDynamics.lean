/-
True Banach-valued time differentiation of the SAME Galerkin shape limit.
The actual closed finite ODE and its proved positive analytic margin
bound the actual derivative at a larger radius. Genuine nonlinear mode
convergence and the certified exponential tails then give strong uniform
derivative convergence at a smaller positive radius. The primary
derivative-limit theorem is applied only AFTER this convergence is proved.
No derivative-right-side, summability or limit derivative is an oracle.
The nonlinear radial-chart time chain and transported-patch PDE remain
separate subsequent obligations.
-/
import EulerLean.Patch.WienerUniformRadiusLimit

noncomputable section
namespace EulerLean.Patch.WienerGalerkinBanachDynamics
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerFiniteHighBand
open WienerCoupledGalerkin WienerRealGalerkinState WienerFiniteRadiusLift WienerFiniteRadiusLinear
open WienerGalerkinLimitGeometry WienerGalerkinActualRhsLimit WienerGalerkinTimeDynamics WienerTimeCompactness
open WienerRadiusRestriction
open scoped Topology BoundedContinuousFunction
local notation "E" => Space ℤ

theorem radius_lift {ρ σ : ℝ} (hrs : ρ≤σ) (N : ℕ) (g : E) :
    radiusOperator hrs 1 (lift σ N g)=lift ρ N g := by
  apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
  rw [physical_coefficients_radiusOperator,coefficients_lift,coefficients_lift]

theorem field_coefficients (ρ η ε t : ℝ) {V : ℝ → Plane → Plane} {N : ℕ} (a : states N)
    (hg : ‖((a:State N).2:E)‖≤1/64) {S : Set Plane}
    (hV : ContinuousOn (V (η^2*t)) S) {R : ℝ} (hball : closedBall (a:State N).1 R⊆S)
    (hη : 0<η) (hηR : η≤R/4) :
    coefficients (weight ρ 1) (stateOperator ρ N
      (realField (by norm_num : (0:ℝ)≤0) η ε V N t a))=
      coefficients (weight 0 1) (shapeField (by norm_num : (0:ℝ)≤0) η ε
        (V (η^2*t)) N (a:State N).1 ((a:State N).2:E)) := by
  rw [stateOperator_eq,coefficients_lift,← coefficients_projection 0 1 N
    (((realField (by norm_num : (0:ℝ)≤0) η ε V N t a):State N).2:E),projection_eq_of_range,
    realField_eq (by norm_num : (0:ℝ)≤0) η ε V N t a hg hV hball hη hηR]
  rfl

theorem actual_banach_derivative {T P : ℝ} (hT : 0≤T) (ε : ℝ)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η : ℝ} (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈closedBall b r,closedBall c R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) (hTP : η^2*T≤P)
    (γ : (N : ℕ) → ℝ → states N)
    (hzero : ∀ N,γ N 0=WienerGalerkinDiskState.diskState N b)
    (hdata : ∀ N t,t∈Icc (0:ℝ) T → ‖((γ N t:State N).2:E)‖≤1/64 ∧ ‖(γ N t:State N).1-b‖≤r)
    (hγ : ∀ N t,t∈Icc (0:ℝ) T → HasDerivAt (γ N)
      (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ N t)) t)
    (hmargin : ∀ N t,t∈Icc (0:ℝ) T → ‖lift (1/64) N ((γ N t:State N).2:E)‖≤1/1024)
    (z : Time T →ᵇ E) (c : Time T →ᵇ Plane) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hshape : TendstoUniformly (lifted (by norm_num : (1/64:ℝ)<1/32) γ φ) z atTop)
    (hcenter : TendstoUniformly (fun n (t:Time T) => (γ (φ n) t:State (φ n)).1) c atTop) :
    ∃ Q : Time T → E,
      (∀ t,coefficients (weight (1/256) 1) (Q t)=fun m =>
        modeField (by norm_num : (0:ℝ)≤1/64) η ε V z c m t) ∧
      ∀ t (ht : t∈Ioo (0:ℝ) T),HasDerivAt (extension hT (fun s:Time T =>
        radiusOperator (by norm_num : (1/256:ℝ)≤1/64) 1 (WienerOrderRestriction.operator (1/64) 1 (z s))))
        (Q ⟨t,Ioo_subset_Icc_self ht⟩) t := by
  have htime (t : Time T) : η^2*(t:ℝ)∈Icc (0:ℝ) P :=
    ⟨mul_nonneg (sq_nonneg η) t.property.1,(mul_le_mul_of_nonneg_left t.property.2 (sq_nonneg η)).trans hTP⟩
  have hball (N : ℕ) (t : Time T) : closedBall (γ N t:State N).1 R⊆S :=
    hballs _ (mem_closedBall_iff_norm.mpr (hdata N t t.property).2)
  let D (ρ : ℝ) (n : ℕ) (t : ℝ) : E := stateOperator ρ (φ n)
    (realField (by norm_num : (0:ℝ)≤0) η ε V (φ n) t (γ (φ n) t))
  let C := (513*|ε|+2000*A*η^2)*WienerDerivativeGain.gainConstant (1/128) (1/64)*(1/1024)+2000*A*η^2
  have hbound (n : ℕ) (t : Time T) : ‖D (1/128) n t‖≤C :=
    WienerGalerkinFixedRadiusRate.field_bound (by norm_num) (by norm_num) (by norm_num)
      (φ n) (γ (φ n) t) η ε t V (by norm_num) (hmargin (φ n) t t.property) hS
      (hDV _ (htime t)) (hdiv _ (htime t)) (hcurl _ (htime t)) hR hA0 (hball _ t)
      (fun x hx => hA _ (htime t) x (hball _ t (sphere_subset_closedBall hx))) hη hηR
  have hRhs := actual_rhs_convergence (by norm_num : (0:ℝ)≤1/64) (by norm_num : (1/64:ℝ)<1/32)
    hT ε hS hconv hDV hdiv hcurl hR hA0 hballs hA hη hηR hTP γ hzero hdata z c φ hφ hshape hcenter
  have hcoeff (m : ℤ) : TendstoUniformly (fun n (t:Time T) => coefficients (weight (1/128) 1) (D (1/128) n t) m)
      (fun t => modeField (by norm_num : (0:ℝ)≤1/64) η ε V z c m t) atTop := by
    have he (n : ℕ) (t : Time T) := congrFun (field_coefficients (1/128) η ε t (γ (φ n) t)
      (hdata (φ n) t t.property).1 (hDV _ (htime t)).continuousOn (hball _ t) hη hηR) m
    simpa only [D,he] using hRhs.1 m
  obtain ⟨H,hH,hdu⟩ := WienerUniformRadiusLimit.uniform_restriction
    (by norm_num : (1/256:ℝ)<1/128) 1 hbound hcoeff
  let Q (t : Time T) := radiusOperator (by norm_num : (1/256:ℝ)≤1/128) 1 (H t)
  have hQ (t : Time T) : coefficients (weight (1/256) 1) (Q t)=
      fun m => modeField (by norm_num : (0:ℝ)≤1/64) η ε V z c m t := by
    rw [physical_coefficients_radiusOperator]
    exact (hH t).1
  have hD (n : ℕ) (t : ℝ) :
      radiusOperator (by norm_num : (1/256:ℝ)≤1/128) 1 (D (1/128) n t)=D (1/256) n t := by
    simp only [D,stateOperator_eq,radius_lift]
  have hdu' : TendstoUniformly (fun n (t:Time T) => D (1/256) n t) Q atTop := by
    simpa only [hD] using hdu
  let L (s : Time T) := radiusOperator (by norm_num : (1/256:ℝ)≤1/64) 1
    (WienerOrderRestriction.operator (1/64) 1 (z s))
  have hlu := (radiusOperator (by norm_num : (1/256:ℝ)≤1/64) 1).uniformContinuous.comp_tendstoUniformly
    ((WienerOrderRestriction.operator (1/64) 1).uniformContinuous.comp_tendstoUniformly hshape)
  have hlift (n : ℕ) (s : Time T) : radiusOperator (by norm_num : (1/256:ℝ)≤1/64) 1
      (WienerOrderRestriction.operator (1/64) 1 (lifted (by norm_num : (1/64:ℝ)<1/32) γ φ n s))=
      lift (1/256) (φ n) ((γ (φ n) s:State (φ n)).2:E) := by
    dsimp only [lifted]
    rw [WienerOrderRestriction.gain_lift,radius_lift]
  have hfun : TendstoUniformly (fun n (s:Time T) => lift (1/256) (φ n) ((γ (φ n) s:State (φ n)).2:E)) L atTop := by
    simpa only [Function.comp_def,hlift] using hlu
  refine ⟨Q,hQ,?_⟩
  intro t ht
  let F (n : ℕ) (s : ℝ) := lift (1/256) (φ n) ((γ (φ n) s:State (φ n)).2:E)
  have hd (n : ℕ) (s : ℝ) (hs : s∈Ioo (0:ℝ) T) : HasDerivAt (F n) (D (1/256) n s) s :=
    hasDerivAt_path (1/256) (hγ (φ n) s (Ioo_subset_Icc_self hs))
  have hder := (uniform_on_extension hT (f:=D (1/256)) hdu').mono Ioo_subset_Icc_self
  have hf (s : ℝ) (hs : s∈Ioo (0:ℝ) T) : Tendsto (fun n => F n s) atTop (𝓝 (extension hT L s)) := by
    simpa only [extension_eq hT _ (Ioo_subset_Icc_self hs)] using hfun.tendsto_at ⟨s,Ioo_subset_Icc_self hs⟩
  have hh := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hder (Eventually.of_forall hd) hf ht
  simpa only [extension_eq hT _ (Ioo_subset_Icc_self ht)] using hh

end EulerLean.Patch.WienerGalerkinBanachDynamics
