/-
Actual nonlinear coefficient/centroid time jets for a nonzero-initial
common Galerkin limit, source PDF86--87. The original REAL finite ODEs,
genuine common shape/center convergence and true projected initial graph
supply all limit geometry. Actual nonlinear RHS convergence then precedes
PRIMARY convergence-of-derivatives, giving every physical Fourier jet and
the literal coupled centroid equation on the OPEN time interval.
No disk initial graph, larger initial strip, desired limit equation,
material derivative along Galerkin centers, endpoint jets or infinite
Banach-valued derivative is assumed. The physical coefficient models are
never identified across radii. No private source is adapted.
-/
import EulerLean.Patch.WienerGalerkinTimeDynamics
import EulerLean.Patch.WienerGalerkinInitialLimitGeometry

noncomputable section
namespace EulerLean.Patch.WienerGalerkinInitialTimeDynamics
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerCoupledGalerkin WienerRealGalerkinState
open WienerFiniteRadiusLift WienerTimeCompactness WienerGalerkinLimitGeometry WienerProjections
open WienerGalerkinActualRhsLimit WienerGalerkinTimeDynamics
open WienerGalerkinRhsConvergence WienerGalerkinCoefficientPath WienerFiniteHighBand
open scoped Topology BoundedContinuousFunction
local notation "E" => Space ℤ

theorem actual_rhs_convergence {ρ σ κ T P : ℝ} (hρ : 0≤ρ) (hrs : ρ<σ) (hT : 0≤T) (hκ : 0<κ)
    (g₀ : E) (hReal : WienerReality.reality g₀=g₀) (hHigh : low g₀=0)
    (ε : ℝ) {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η : ℝ} (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈closedBall b r,closedBall c R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) (hTP : η^2*T≤P)
    (γ : (N : ℕ) → ℝ → states N)
    (hinit : ∀ N,γ N 0=WienerGalerkinInitialCurve.initialState N b
      (WienerRadiusRestriction.radiusOperator hκ.le 1 g₀)
      (WienerChartRadiusCompatibility.preserves_reality hκ.le g₀ hReal))
    (hdata : ∀ N t,t∈Icc (0:ℝ) T → ‖((γ N t:State N).2:E)‖≤1/64 ∧ ‖(γ N t:State N).1-b‖≤r)
    (z : Time T →ᵇ E) (c : Time T →ᵇ Plane) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hshape : TendstoUniformly (lifted hrs γ φ) z atTop)
    (hcenter : TendstoUniformly (fun n (t:Time T) => (γ (φ n) t:State (φ n)).1) c atTop) :
    (∀ m,TendstoUniformly (fun n (t:Time T) => coefficients (weight 0 1)
      (shapeField (by norm_num : (0:ℝ)≤0) η ε (V (η^2*t)) (φ n)
        (γ (φ n) t:State (φ n)).1 ((γ (φ n) t:State (φ n)).2:E)) m)
      (modeField hρ η ε V z c m) atTop) ∧
    TendstoUniformly (fun n (t:Time T) => η • RadialExteriorOperator.mean η (V (η^2*t))
      (γ (φ n) t:State (φ n)).1 (graph (by norm_num : (0:ℝ)≤0) (φ n) ((γ (φ n) t:State (φ n)).2:E)))
      (centerField hρ η V z c) atTop := by
  have htime (t : Time T) : η^2*(t:ℝ)∈Icc (0:ℝ) P :=
    ⟨mul_nonneg (sq_nonneg η) t.property.1,(mul_le_mul_of_nonneg_left t.property.2 (sq_nonneg η)).trans hTP⟩
  have hbase := uniform_base_convergence hρ hrs γ φ hshape
  have hgeom := WienerGalerkinInitialLimitGeometry.limit_geometry
    hρ hrs hT hκ g₀ hReal hHigh γ φ hφ b hinit (fun N t ht => (hdata N t ht).1) hshape
  have hlow (N : ℕ) (t : Time T) : low ((γ N t:State N).2:E)=0 := by
    rw [← projection_eq_of_range N (γ N t:State N).2]
    exact projection_low _ _
  have hgood (N : ℕ) (t : Time T) : ‖((γ N t:State N).2:E)‖≤1/64 ∧
      low ((γ N t:State N).2:E)=0 ∧ WienerReality.reality ((γ N t:State N).2:E)=((γ N t:State N).2:E) :=
    ⟨(hdata N t t.property).1,hlow N t,(mem_states_iff _ _).mp (γ N t).property⟩
  have hFgood (n : ℕ) (t : Time T) : ‖toBase hρ (lifted hrs γ φ n t)‖≤1/64 ∧
      low (toBase hρ (lifted hrs γ φ n t))=0 ∧
      WienerReality.reality (toBase hρ (lifted hrs γ φ n t))=toBase hρ (lifted hrs γ φ n t) := by
    dsimp only [lifted]
    rw [toBase_gain_lift]
    exact hgood (φ n) t
  have hzgood (t : Time T) : ‖toBase hρ (z t)‖≤1/64 ∧ low (toBase hρ (z t))=0 ∧
      WienerReality.reality (toBase hρ (z t))=toBase hρ (z t) :=
    ⟨(hgeom.2.1 t).2.2,(hgeom.2.1 t).2.1,(hgeom.2.1 t).1⟩
  have hB (n : ℕ) (t : Time T) : closedBall (γ (φ n) t:State (φ n)).1 R⊆S :=
    hballs _ (mem_closedBall_iff_norm.mpr (hdata (φ n) t t.property).2)
  have hc (t : Time T) : closedBall (c t) R⊆S := by
    apply hballs
    apply mem_closedBall_iff_norm.mpr
    exact le_of_tendsto ((hcenter.tendsto_at t).sub_const b).norm
      (Eventually.of_forall (fun n => (hdata (φ n) t t.property).2))
  have hmode := uniform_rhs hρ φ hφ ε hS hconv (fun t => hDV _ (htime t))
    (fun t => hdiv _ (htime t)) (fun t => hcurl _ (htime t)) hR hA0 (fun t => hA _ (htime t))
    hη hηR z.continuous hFgood hzgood hB hc hshape hcenter
  refine ⟨?_,?_⟩
  · intro m
    have heq (n : ℕ) (t : Time T) := congrFun
      (finite_field_eq hρ hrs η ε (V (η^2*t)) (φ n) (γ (φ n) t:State (φ n)).1 (γ (φ n) t:State (φ n)).2) m
    change TendstoUniformly _ (fun t:Time T => if 2≤|(m:ℝ)| then
      rhs hρ η ε (V (η^2*t)) (c t) (z t) m else 0) atTop
    simpa only [← heq,lifted] using hmode m
  · have hm := WienerExteriorCoefficientLimit.uniform_mean (by norm_num : (0:ℝ)≤0) hS hconv
      (fun t => hDV _ (htime t)) (fun t => hdiv _ (htime t)) (fun t => hcurl _ (htime t))
      hR hA0 (fun t => hA _ (htime t)) hη hηR (fun n t => hgood (φ n) t) hzgood hB hc hbase hcenter
    let L : Plane →L[ℝ] Plane := η • ContinuousLinearMap.id ℝ Plane
    have hL (x : Plane) : L x=η • x := rfl
    have hGraph (n : ℕ) (t : Time T) : graph (by norm_num : (0:ℝ)≤0) (φ n) ((γ (φ n) t:State (φ n)).2:E)=
        WienerAreaChartGeometry.radialCoefficients (by norm_num : (0:ℝ)≤0) ((γ (φ n) t:State (φ n)).2:E) := by
      rw [graph,projection_eq_of_range]
    change TendstoUniformly _ (fun t:Time T => η • RadialExteriorOperator.mean η (V (η^2*t)) (c t)
      (WienerAreaChartGeometry.radialCoefficients (by norm_num : (0:ℝ)≤0) (toBase hρ (z t)))) atTop
    simpa only [Function.comp_def,hL,hGraph] using L.uniformContinuous.comp_tendstoUniformly hm


theorem actual_limit_derivatives {ρ σ κ T P : ℝ} (hρ : 0≤ρ) (hrs : ρ<σ) (hT : 0≤T) (hκ : 0<κ)
    (g₀ : E) (hReal : WienerReality.reality g₀=g₀) (hHigh : low g₀=0)
    (ε : ℝ) {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η : ℝ} (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈closedBall b r,closedBall c R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) (hTP : η^2*T≤P)
    (γ : (N : ℕ) → ℝ → states N)
    (hinit : ∀ N,γ N 0=WienerGalerkinInitialCurve.initialState N b
      (WienerRadiusRestriction.radiusOperator hκ.le 1 g₀)
      (WienerChartRadiusCompatibility.preserves_reality hκ.le g₀ hReal))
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
  have hRhs := actual_rhs_convergence hρ hrs hT hκ g₀ hReal hHigh ε hS hconv hDV hdiv hcurl hR hA0 hballs hA
    hη hηR hTP γ hinit hdata z c φ hφ hshape hcenter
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


end EulerLean.Patch.WienerGalerkinInitialTimeDynamics
