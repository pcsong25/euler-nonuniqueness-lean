/-
Genuine time derivatives of the SAME common Galerkin limits, PDF86.
The original coefficient and centroid jets and the DERIVED uniform
nonlinear right-side convergence satisfy the primary derivative-limit
theorem. Clamping defines continuous representatives outside the closed
interval; derivative conclusions are honestly on its OPEN interior.
No bounded-derivative-only upgrade or assumed RHS/limit equation is used.
The physical contour transport/identification remains a subsequent step.
-/
import EulerLean.Patch.WienerGalerkinActualRhsLimit
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

noncomputable section
namespace EulerLean.Patch.WienerGalerkinTimeDynamics
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerFiniteHighBand
open WienerCoupledGalerkin WienerRealGalerkinState WienerFiniteRadiusLift WienerGalerkinLimitGeometry
open WienerTimeCompactness WienerGalerkinActualRhsLimit WienerGalerkinCoefficientPath
open scoped Topology BoundedContinuousFunction
local notation "E" => Space ℤ

def extension {T : ℝ} (hT : 0≤T) {F : Type*} (f : Time T → F) (t : ℝ) : F :=
  f (projIcc 0 T hT t)

theorem extension_eq {T : ℝ} (hT : 0≤T) {F : Type*} (f : Time T → F) {t : ℝ}
    (ht : t∈Icc (0:ℝ) T) : extension hT f t=f ⟨t,ht⟩ := by
  simp only [extension,projIcc_of_mem hT ht]

theorem continuous_extension {T : ℝ} (hT : 0≤T) {F : Type*} [TopologicalSpace F]
    {f : Time T → F} (hf : Continuous f) : Continuous (extension hT f) :=
  hf.comp (continuous_projIcc (h:=hT))

theorem uniform_on_extension {T : ℝ} (hT : 0≤T) {F : Type*} [UniformSpace F]
    {f : ℕ → ℝ → F} {z : Time T → F}
    (hu : TendstoUniformly (fun n (t:Time T) => f n t) z atTop) :
    TendstoUniformlyOn f (extension hT z) atTop (Icc (0:ℝ) T) := by
  apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
  have he (t : Time T) : extension hT z t=z t := extension_eq hT z t.property
  simpa only [Function.comp_def,he] using hu

theorem actual_limit_derivatives {ρ σ T P : ℝ} (hρ : 0≤ρ) (hrs : ρ<σ) (hT : 0≤T)
    (ε : ℝ) {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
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
    (hγ : ∀ N t,t∈Icc (0:ℝ) T →
      HasDerivAt (γ N) (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ N t)) t)
    (z : Time T →ᵇ E) (c : Time T →ᵇ Plane) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hshape : TendstoUniformly (lifted hrs γ φ) z atTop)
    (hcenter : TendstoUniformly (fun n (t:Time T) => (γ (φ n) t:State (φ n)).1) c atTop) :
    ∀ t (ht : t∈Ioo (0:ℝ) T),
      (∀ m,HasDerivAt (extension hT (fun s:Time T => coefficients (weight ρ 2) (z s) m))
        (modeField hρ η ε V z c m ⟨t,Ioo_subset_Icc_self ht⟩) t) ∧
      HasDerivAt (extension hT (c:Time T → Plane))
        (centerField hρ η V z c ⟨t,Ioo_subset_Icc_self ht⟩) t := by
  have hRhs := actual_rhs_convergence hρ hrs hT ε hS hconv hDV hdiv hcurl hR hA0 hballs hA
    hη hηR hTP γ hzero hdata z c φ hφ hshape hcenter
  have htime (t : ℝ) (ht : t∈Icc (0:ℝ) T) : η^2*t∈Icc (0:ℝ) P :=
    ⟨mul_nonneg (sq_nonneg η) ht.1,(mul_le_mul_of_nonneg_left ht.2 (sq_nonneg η)).trans hTP⟩
  intro t ht
  have htcc := Ioo_subset_Icc_self ht
  refine ⟨?_,?_⟩
  · intro m
    let f (n : ℕ) := coefficientPath (γ (φ n)) m
    let df (n : ℕ) (s : ℝ) := coefficients (weight 0 1)
      (shapeField (by norm_num : (0:ℝ)≤0) η ε (V (η^2*s)) (φ n)
        (γ (φ n) s:State (φ n)).1 ((γ (φ n) s:State (φ n)).2:E)) m
    have hd (n : ℕ) (s : ℝ) (hs : s∈Ioo (0:ℝ) T) : HasDerivAt (f n) (df n s) s :=
      hasDerivAt_coefficient (hγ (φ n) s (Ioo_subset_Icc_self hs))
        (hdata (φ n) s (Ioo_subset_Icc_self hs)).1 (hDV _ (htime s (Ioo_subset_Icc_self hs))).continuousOn
        (hballs _ (mem_closedBall_iff_norm.mpr (hdata (φ n) s (Ioo_subset_Icc_self hs)).2)) hη hηR m
    have hdu := (uniform_on_extension hT (f:=df) (hRhs.1 m)).mono Ioo_subset_Icc_self
    have hcoeff := (coefficientCLM (weight ρ 2) m).uniformContinuous.comp_tendstoUniformly hshape
    have heq (n : ℕ) (s : Time T) : coefficientCLM (weight ρ 2) m (lifted hrs γ φ n s)=f n s := by
      change coefficients (weight ρ 2) (WienerDerivativeGain.operator hrs 1 (lift σ (φ n)
        ((γ (φ n) s:State (φ n)).2:E))) m=coefficients (weight 0 1) ((γ (φ n) s:State (φ n)).2:E) m
      rw [WienerDerivativeGain.physical_coefficients_operator,coefficients_lift,
        ← coefficients_projection 0 1 (φ n) ((γ (φ n) s:State (φ n)).2:E),projection_eq_of_range]
    have hf (s : ℝ) (hs : s∈Ioo (0:ℝ) T) :
        Tendsto (fun n => f n s) atTop (𝓝 (extension hT (fun s:Time T => coefficients (weight ρ 2) (z s) m) s)) := by
      have hp := hcoeff.tendsto_at (⟨s,Ioo_subset_Icc_self hs⟩:Time T)
      simpa only [Function.comp_def,heq,coefficientCLM_apply,extension_eq hT _ (Ioo_subset_Icc_self hs)] using hp
    have hh := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hdu (Eventually.of_forall hd) hf ht
    simpa only [extension_eq hT _ htcc] using hh
  · let f (n : ℕ) (s : ℝ) := (γ (φ n) s:State (φ n)).1
    let df (n : ℕ) (s : ℝ) := η • RadialExteriorOperator.mean η (V (η^2*s)) (γ (φ n) s:State (φ n)).1
      (graph (by norm_num : (0:ℝ)≤0) (φ n) ((γ (φ n) s:State (φ n)).2:E))
    have hd (n : ℕ) (s : ℝ) (hs : s∈Ioo (0:ℝ) T) : HasDerivAt (f n) (df n s) s :=
      WienerGalerkinCentroidRate.hasDerivAt_center (by norm_num : (0:ℝ)≤0) (hγ (φ n) s (Ioo_subset_Icc_self hs))
    have hdu := (uniform_on_extension hT (f:=df) hRhs.2).mono Ioo_subset_Icc_self
    have hf (s : ℝ) (hs : s∈Ioo (0:ℝ) T) : Tendsto (fun n => f n s) atTop (𝓝 (extension hT (c:Time T → Plane) s)) := by
      simpa only [extension_eq hT _ (Ioo_subset_Icc_self hs)] using hcenter.tendsto_at ⟨s,Ioo_subset_Icc_self hs⟩
    have hh := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hdu (Eventually.of_forall hd) hf ht
    simpa only [extension_eq hT _ htcc] using hh

end EulerLean.Patch.WienerGalerkinTimeDynamics
