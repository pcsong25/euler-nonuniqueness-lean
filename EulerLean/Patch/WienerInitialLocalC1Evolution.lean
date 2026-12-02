/-
An actual nonzero-initial source-data-only local C1 analytic evolution,
source PDF86--87 restart prerequisite. ONE available initial radius kappa,
actual real HIGH state and small initial norm construct common finite
curves before all cutoffs, then ONE common centroid/shape limit. Genuine
nonzero norm growth and radius gains supply the actual Banach derivative
and its continuity before primary C1 calculus. The selected radial chart
is differentiated only after the genuine analytic state path is C1.
Both the original initial physical graph and center are preserved by
true projection convergence. No disk start, larger strip, finite/limit
trajectory, derivative, margin or nonlinear RHS oracle is an input.
This is a local analytic construction, not a contour transport, restart
matching or uniform-in-eta continuation theorem.
-/
import EulerLean.Patch.WienerLocalC1Evolution
import EulerLean.Patch.WienerGalerkinInitialCommonCompactness
import EulerLean.Patch.WienerGalerkinInitialAnalyticMargin
import EulerLean.Patch.WienerGalerkinInitialDerivativeContinuity

noncomputable section
namespace EulerLean.Patch.WienerInitialLocalC1Evolution
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerProjections
open WienerCoupledGalerkin WienerRealGalerkinState WienerGalerkinLimitGeometry WienerTimeCompactness
open WienerGalerkinActualRhsLimit WienerGalerkinTimeDynamics WienerRadiusRestriction WienerLocalC1Evolution
open scoped Topology BoundedContinuousFunction ContDiff
local notation "E" => Space ℤ

theorem exists_local_evolution (ε : ℝ) {κ:ℝ} (hκ:0<κ) (hκq:κ≤1/4)
    (g₀:E) (hReal:WienerReality.reality g₀=g₀) (hHigh:low g₀=0) {P : ℝ} (hP : 0<P)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 P ×ˢ S))
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η : ℝ} (hr : 0<r) (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈closedBall b r,closedBall c R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4)
    (hInitialSmall:‖g₀‖≤min (r/8) (1/1024:ℝ)/8) :
    ∃ (T : ℝ) (hT : 0<T),η^2*T≤P ∧ ∃ z : Time T →ᵇ E,∃ c : Time T →ᵇ Plane,∃ Q : Time T → E, Continuous Q ∧
      let g (t : Time T) := WienerOrderRestriction.operator (κ/8) 1 (z t)
      Continuous g ∧
      ContDiffOn ℝ 1 (extension hT.le (fun s:Time T =>
        radiusOperator (show κ/32≤κ/8 from (div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)).le) 1 (g s))) (Ioo (0:ℝ) T) ∧
      ContDiffOn ℝ 1 (fun t => WienerChartProfileConvergence.radialState (show 0≤κ/32 from div_nonneg hκ.le (by norm_num))
        (extension hT.le (fun s:Time T => radiusOperator (show κ/32≤κ/8 from (div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)).le) 1 (g s)) t))
        (Ioo (0:ℝ) T) ∧ g ⟨0,le_rfl,hT.le⟩=
        radiusOperator (show κ/8≤κ from div_le_self hκ.le (by norm_num)) 1 g₀ ∧ c ⟨0,le_rfl,hT.le⟩=b ∧
      (∀ t,WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/1024 ∧
        Summable (fun m => weight (κ/8) 2 m*‖coefficients (weight (κ/8) 1) (g t) m‖) ∧
        WienerAreaChartGeometry.radialCoefficients (by norm_num : (0:ℝ)≤0) (toBase (show 0≤κ/8 from div_nonneg hκ.le (by norm_num)) (z t))=
          WienerAreaChartGeometry.radialCoefficients (show 0≤κ/8 from div_nonneg hκ.le (by norm_num)) (g t)) ∧
      (∀ t,coefficients (weight (κ/32) 1) (Q t)=fun m =>
        modeField (show 0≤κ/8 from div_nonneg hκ.le (by norm_num)) η ε V z c m t) ∧
      ∀ t (ht : t∈Ioo (0:ℝ) T),
        HasDerivAt (extension hT.le (fun s:Time T =>
          radiusOperator (show κ/32≤κ/8 from (div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)).le) 1 (g s))) (Q ⟨t,Ioo_subset_Icc_self ht⟩) t ∧
        HasDerivAt (extension hT.le (c:Time T → Plane))
          (centerField (show 0≤κ/8 from div_nonneg hκ.le (by norm_num)) η V z c ⟨t,Ioo_subset_Icc_self ht⟩) t := by
  obtain ⟨T,hT,hTP,γ,hγ,z,c,φ,hφ,_,_,hu,hRest⟩ :=
    WienerGalerkinInitialCommonCompactness.exists_common_subsequence ε hκ hκq g₀ hReal hHigh hP
      hS hconv hV hDV hdiv hcurl hr hR hA0 hballs hA hη hηR hInitialSmall
  have hc:=hRest.2.2.2.1
  have hinit (N : ℕ) := (hγ N).1
  have hInitial (N:ℕ):‖WienerFiniteRadiusLift.lift κ N ((γ N 0:State N).2:E)‖≤1/2048 := by
    rw [hinit N]
    exact (WienerGalerkinInitialProjection.initial_norm_bound hκ.le N g₀).trans
      (hInitialSmall.trans (by have hh:=min_le_right (r/8) (1/1024:ℝ); linarith))
  have hdata (N : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) T) := (hγ N).2.2 t ht
  obtain ⟨τ,hτ,hτT,hm,hlim⟩ := WienerGalerkinInitialAnalyticMargin.stronger_margin hκ hκq
    (by linarith : κ/8≤κ/2) (show κ/8<κ/4 from div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)) hT ε hS hDV hdiv hcurl
    hR hA0 hη hηR hTP γ hInitial (fun N => (hγ N).2.1)
    (fun N t ht => (hdata N t ht).1)
    (fun N t ht => hballs _ (mem_closedBall_iff_norm.mpr (hdata N t ht).2.2.le)) hA z φ hu
  let ι : C(Time τ,Time T) := ⟨fun t => ⟨t,t.property.1,t.property.2.trans hτT⟩,
    continuous_subtype_val.subtype_mk (fun t => ⟨t.property.1,t.property.2.trans hτT⟩)⟩
  let zτ := WienerGalerkinAnalyticMargin.restricted hτT z
  let cτ := c.compContinuous ι
  have hsub : Icc (0:ℝ) τ⊆Icc (0:ℝ) T := Icc_subset_Icc le_rfl hτT
  have hτP : η^2*τ≤P := (mul_le_mul_of_nonneg_left hτT (sq_nonneg η)).trans hTP
  have huτ : TendstoUniformly (lifted (show κ/8<κ/4 from div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)) γ φ) zτ atTop := hu.comp ι
  have hcτ : TendstoUniformly (fun n (t:Time τ) => (γ (φ n) t:State (φ n)).1) cτ atTop := hc.comp ι
  have hdτ (N : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) τ) :
      ‖((γ N t:State N).2:E)‖≤1/64 ∧ ‖(γ N t:State N).1-b‖≤r :=
    ⟨(hdata N t (hsub ht)).2.1.le,(hdata N t (hsub ht)).2.2.le⟩
  have hjτ (N : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) τ) := (hdata N t (hsub ht)).1
  obtain ⟨Q,hQ,hD⟩ := WienerGalerkinInitialBanachDynamics.actual_banach_derivative
    (by positivity : 0<κ/8) (by linarith : κ/8≤1/4) (show κ/8<κ/4 from div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)) hκ hτ.le g₀ hReal hHigh ε hS hconv hDV hdiv hcurl
    hR hA0 hballs hA hη hηR hτP γ hinit hdτ hjτ hm zτ cτ φ hφ huτ hcτ
  have hQc := WienerGalerkinInitialDerivativeContinuity.actual_continuous_derivative
    (by positivity : 0<κ/8) (by linarith : κ/8≤1/4) (show κ/8<κ/4 from div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)) hκ hτ g₀ hReal hHigh ε hS hconv hDV hdiv hcurl
    hR hA0 hballs hA hη hηR hτP γ hinit hdτ (fun N => ((hγ N).2.1).mono hsub) hjτ hm zτ cτ φ hφ huτ hcτ Q hQ
  have hdivRadius:(κ/8)/4=κ/32:=by ring
  simp only [hdivRadius] at hQ hD
  let f (s : Time τ) := radiusOperator (show κ/32≤κ/8 from (div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)).le) 1
    (WienerOrderRestriction.operator (κ/8) 1 (zτ s))
  have hfC : ContDiffOn ℝ 1 (extension hτ.le f) (Ioo (0:ℝ) τ) := contDiffOn_path hτ.le hQc hD
  have hsmall (t : ℝ) (ht : t∈Ioo (0:ℝ) τ) : ‖extension hτ.le f t‖<1/64 := by
    rw [extension_eq hτ.le f (Ioo_subset_Icc_self ht)]
    exact ((WienerChartRadiusCompatibility.norm_radius_le (show κ/32≤κ/8 from (div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)).le) _).trans
      (hlim ⟨t,Ioo_subset_Icc_self ht⟩)).trans_lt (by norm_num)
  have hout : ContDiffOn ℝ 1 (WienerChartProfileConvergence.radialState (show 0≤κ/32 from div_nonneg hκ.le (by norm_num)))
      (ball (0:E) (1/64)) := by
    intro a ha
    exact (((WienerAreaChartAnalytic.contDiffAt_radialState (show 0≤κ/32 from div_nonneg hκ.le (by norm_num)) a
      (mem_ball_zero_iff.mp ha)).restrict_scalars ℝ).of_le (by simp)).contDiffWithinAt
  have hRadialC := hout.comp hfC (fun t ht => mem_ball_zero_iff.mpr (hsmall t ht))
  have hG := WienerGalerkinInitialLimitGeometry.limit_geometry (show 0≤κ/8 from div_nonneg hκ.le (by norm_num)) (show κ/8<κ/4 from div_lt_div_of_pos_left hκ (by norm_num) (by norm_num))
    hτ.le hκ g₀ hReal hHigh γ φ hφ b hinit (fun N t ht => (hdτ N t ht).1) huτ
  have hC := WienerGalerkinInitialTimeDynamics.actual_limit_derivatives (show 0≤κ/8 from div_nonneg hκ.le (by norm_num)) (show κ/8<κ/4 from div_lt_div_of_pos_left hκ (by norm_num) (by norm_num))
    hτ.le hκ g₀ hReal hHigh ε hS hconv hDV hdiv hcurl hR hA0 hballs hA hη hηR hτP γ hinit hdτ hjτ zτ cτ φ hφ huτ hcτ
  have hg0 : WienerOrderRestriction.operator (κ/8) 1 (zτ ⟨0,le_rfl,hτ.le⟩)=
      radiusOperator (show κ/8≤κ from div_le_self hκ.le (by norm_num)) 1 g₀ := by
    apply WeightedWienerAlgebra.coefficients_injective (weight_pos (κ/8) 1)
    rw [WienerOrderRestriction.physical_coefficients,physical_coefficients_radiusOperator]
    have hh:=congrArg (coefficients (weight 0 1)) hG.2.2
    simpa only [WienerGalerkinLimitGeometry.physical_coefficients,
      physical_coefficients_radiusOperator] using hh
  have hc0 : cτ ⟨0,le_rfl,hτ.le⟩=b := by
    have hh := hcτ.tendsto_at (⟨0,le_rfl,hτ.le⟩:Time τ)
    have hh' : Tendsto (fun _:ℕ => b) atTop (𝓝 (cτ ⟨0,le_rfl,hτ.le⟩)) := by
      simpa only [hinit,WienerGalerkinInitialCurve.initialState] using hh
    exact tendsto_nhds_unique hh' tendsto_const_nhds
  refine ⟨τ,hτ,hτP,zτ,cτ,Q,hQc,(WienerOrderRestriction.operator (κ/8) 1).continuous.comp zτ.continuous,
    hfC,hRadialC,hg0,hc0,?_,hQ,fun t ht => ⟨hD t ht,(hC t ht).2⟩⟩
  intro t
  have hp := WienerPositiveRadiusGeometry.order_geometry (show 0≤κ/8 from div_nonneg hκ.le (by norm_num)) (zτ t)
    (hG.2.1 t).1 (hG.2.1 t).2.1
  exact ⟨hp.1,hp.2,hlim t,(WienerPositiveRadiusGeometry.order_second_order (κ/8) (zτ t)).1,
    WienerPositiveRadiusGeometry.same_radial_coefficients (show 0≤κ/8 from div_nonneg hκ.le (by norm_num)) (zτ t)
      ((hlim t).trans (by norm_num))⟩


end EulerLean.Patch.WienerInitialLocalC1Evolution
