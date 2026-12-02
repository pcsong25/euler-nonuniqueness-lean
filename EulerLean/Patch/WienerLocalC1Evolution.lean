/-
Actual source-data-only C1 time evolution on a positive analytic radius.
The SAME common Galerkin limit is retained. Actual finite closed C1 jets
and genuine strong derivative convergence give continuous Q before the
primary C1 criterion. The actual analytic selected area chart then gives
C1 time regularity of the SAME radial coefficient state. No continuous
derivative, trajectory, weighted-smallness or time-chart oracle is an
input. Full normal-velocity reconstruction, contour transport and patch
identification remain separate obligations, source PDF85-86.
-/
import EulerLean.Patch.WienerGalerkinDerivativeContinuity

noncomputable section
namespace EulerLean.Patch.WienerLocalC1Evolution
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerProjections
open WienerCoupledGalerkin WienerRealGalerkinState WienerGalerkinLimitGeometry WienerTimeCompactness
open WienerGalerkinActualRhsLimit WienerGalerkinTimeDynamics WienerRadiusRestriction
open scoped Topology BoundedContinuousFunction ContDiff
local notation "E" => Space ℤ

theorem contDiffOn_path {T : ℝ} (hT : 0≤T) {f : Time T → E} {Q : Time T → E}
    (hQ : Continuous Q) (hD : ∀ t (ht : t∈Ioo (0:ℝ) T),
      HasDerivAt (extension hT f) (Q ⟨t,Ioo_subset_Icc_self ht⟩) t) :
    ContDiffOn ℝ 1 (extension hT f) (Ioo (0:ℝ) T) := by
  rw [show (1:ℕ∞ω)=0+1 from rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht => (hD t ht).differentiableAt.differentiableWithinAt,by simp,contDiffOn_zero.mpr ?_⟩
  apply (continuous_extension hT hQ).continuousOn.congr
  intro t ht
  rw [(hD t ht).deriv,extension_eq hT _ (Ioo_subset_Icc_self ht)]

theorem exists_local_evolution (ε : ℝ) {P : ℝ} (hP : 0<P)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 P ×ˢ S))
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η : ℝ} (hr : 0<r) (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈closedBall b r,closedBall c R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) :
    ∃ (T : ℝ) (hT : 0<T),η^2*T≤P ∧ ∃ z : Time T →ᵇ E,∃ c : Time T →ᵇ Plane,∃ Q : Time T → E, Continuous Q ∧
      let g (t : Time T) := WienerOrderRestriction.operator (1/64) 1 (z t)
      Continuous g ∧
      ContDiffOn ℝ 1 (extension hT.le (fun s:Time T =>
        radiusOperator (by norm_num : (1/256:ℝ)≤1/64) 1 (g s))) (Ioo (0:ℝ) T) ∧
      ContDiffOn ℝ 1 (fun t => WienerChartProfileConvergence.radialState (by norm_num : (0:ℝ)≤1/256)
        (extension hT.le (fun s:Time T => radiusOperator (by norm_num : (1/256:ℝ)≤1/64) 1 (g s)) t))
        (Ioo (0:ℝ) T) ∧ g ⟨0,le_rfl,hT.le⟩=0 ∧ c ⟨0,le_rfl,hT.le⟩=b ∧
      (∀ t,WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/1024 ∧
        Summable (fun m => weight (1/64) 2 m*‖coefficients (weight (1/64) 1) (g t) m‖) ∧
        WienerAreaChartGeometry.radialCoefficients (by norm_num : (0:ℝ)≤0) (toBase (by norm_num : (0:ℝ)≤1/64) (z t))=
          WienerAreaChartGeometry.radialCoefficients (by norm_num : (0:ℝ)≤1/64) (g t)) ∧
      (∀ t,coefficients (weight (1/256) 1) (Q t)=fun m =>
        modeField (by norm_num : (0:ℝ)≤1/64) η ε V z c m t) ∧
      ∀ t (ht : t∈Ioo (0:ℝ) T),
        HasDerivAt (extension hT.le (fun s:Time T =>
          radiusOperator (by norm_num : (1/256:ℝ)≤1/64) 1 (g s))) (Q ⟨t,Ioo_subset_Icc_self ht⟩) t ∧
        HasDerivAt (extension hT.le (c:Time T → Plane))
          (centerField (by norm_num : (0:ℝ)≤1/64) η V z c ⟨t,Ioo_subset_Icc_self ht⟩) t := by
  obtain ⟨T,hT,hTP,γ,hγ,z,c,φ,hφ,_,_,hu,hc⟩ :=
    WienerGalerkinCommonCompactness.exists_common_subsequence ε hP hS hconv hV hDV hdiv hcurl
      hr hR hA0 hballs hA hη hηR
  have hzero (N : ℕ) := (hγ N).1
  have hdata (N : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) T) := (hγ N).2.2 t ht
  obtain ⟨τ,hτ,hτT,hm,hlim⟩ := WienerGalerkinAnalyticMargin.stronger_margin hT ε hS hDV hdiv hcurl
    hR hA0 hη hηR hTP γ
    (fun N => by rw [hzero,WienerGalerkinDiskState.diskState_shape]) (fun N => (hγ N).2.1)
    (fun N t ht => (hdata N t ht).1)
    (fun N t ht => hballs _ (mem_closedBall_iff_norm.mpr (hdata N t ht).2.2.le)) hA z φ hu
  let ι : C(Time τ,Time T) := ⟨fun t => ⟨t,t.property.1,t.property.2.trans hτT⟩,
    continuous_subtype_val.subtype_mk (fun t => ⟨t.property.1,t.property.2.trans hτT⟩)⟩
  let zτ := WienerGalerkinAnalyticMargin.restricted hτT z
  let cτ := c.compContinuous ι
  have hsub : Icc (0:ℝ) τ⊆Icc (0:ℝ) T := Icc_subset_Icc le_rfl hτT
  have hτP : η^2*τ≤P := (mul_le_mul_of_nonneg_left hτT (sq_nonneg η)).trans hTP
  have huτ : TendstoUniformly (lifted (by norm_num : (1/64:ℝ)<1/32) γ φ) zτ atTop := hu.comp ι
  have hcτ : TendstoUniformly (fun n (t:Time τ) => (γ (φ n) t:State (φ n)).1) cτ atTop := hc.comp ι
  have hdτ (N : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) τ) :
      ‖((γ N t:State N).2:E)‖≤1/64 ∧ ‖(γ N t:State N).1-b‖≤r :=
    ⟨(hdata N t (hsub ht)).2.1.le,(hdata N t (hsub ht)).2.2.le⟩
  have hjτ (N : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) τ) := (hdata N t (hsub ht)).1
  obtain ⟨Q,hQ,hD⟩ := WienerGalerkinBanachDynamics.actual_banach_derivative hτ.le ε hS hconv hDV hdiv hcurl
    hR hA0 hballs hA hη hηR hτP γ hzero hdτ hjτ hm zτ cτ φ hφ huτ hcτ
  have hQc := WienerGalerkinDerivativeContinuity.actual_continuous_derivative hτ ε hS hconv hDV hdiv hcurl
    hR hA0 hballs hA hη hηR hτP γ hzero hdτ (fun N => ((hγ N).2.1).mono hsub) hjτ hm zτ cτ φ hφ huτ hcτ Q hQ
  let f (s : Time τ) := radiusOperator (by norm_num : (1/256:ℝ)≤1/64) 1
    (WienerOrderRestriction.operator (1/64) 1 (zτ s))
  have hfC : ContDiffOn ℝ 1 (extension hτ.le f) (Ioo (0:ℝ) τ) := contDiffOn_path hτ.le hQc hD
  have hsmall (t : ℝ) (ht : t∈Ioo (0:ℝ) τ) : ‖extension hτ.le f t‖<1/64 := by
    rw [extension_eq hτ.le f (Ioo_subset_Icc_self ht)]
    exact ((WienerChartRadiusCompatibility.norm_radius_le (by norm_num : (1/256:ℝ)≤1/64) _).trans
      (hlim ⟨t,Ioo_subset_Icc_self ht⟩)).trans_lt (by norm_num)
  have hout : ContDiffOn ℝ 1 (WienerChartProfileConvergence.radialState (by norm_num : (0:ℝ)≤1/256))
      (ball (0:E) (1/64)) := by
    intro a ha
    exact (((WienerAreaChartAnalytic.contDiffAt_radialState (by norm_num : (0:ℝ)≤1/256) a
      (mem_ball_zero_iff.mp ha)).restrict_scalars ℝ).of_le (by simp)).contDiffWithinAt
  have hRadialC := hout.comp hfC (fun t ht => mem_ball_zero_iff.mpr (hsmall t ht))
  have hG := limit_geometry (by norm_num : (0:ℝ)≤1/64) (by norm_num : (1/64:ℝ)<1/32)
    hτ.le γ φ b hzero (fun N t ht => (hdτ N t ht).1) huτ
  have hC := actual_limit_derivatives (by norm_num : (0:ℝ)≤1/64) (by norm_num : (1/64:ℝ)<1/32)
    hτ.le ε hS hconv hDV hdiv hcurl hR hA0 hballs hA hη hηR hτP γ hzero hdτ hjτ zτ cτ φ hφ huτ hcτ
  have hg0 : WienerOrderRestriction.operator (1/64) 1 (zτ ⟨0,le_rfl,hτ.le⟩)=0 := by
    apply WienerPositiveRadiusGeometry.radius_injective (by norm_num : (0:ℝ)≤1/64) 1
    rw [← WienerOrderRestriction.toBase_eq_radius,hG.2.2,map_zero]
  have hc0 : cτ ⟨0,le_rfl,hτ.le⟩=b := by
    have hh := hcτ.tendsto_at (⟨0,le_rfl,hτ.le⟩:Time τ)
    have hh' : Tendsto (fun _:ℕ => b) atTop (𝓝 (cτ ⟨0,le_rfl,hτ.le⟩)) := by
      simpa only [hzero,WienerGalerkinDiskState.diskState_center] using hh
    exact tendsto_nhds_unique hh' tendsto_const_nhds
  refine ⟨τ,hτ,hτP,zτ,cτ,Q,hQc,(WienerOrderRestriction.operator (1/64) 1).continuous.comp zτ.continuous,
    hfC,hRadialC,hg0,hc0,?_,hQ,fun t ht => ⟨hD t ht,(hC t ht).2⟩⟩
  intro t
  have hp := WienerPositiveRadiusGeometry.order_geometry (by norm_num : (0:ℝ)≤1/64) (zτ t)
    (hG.2.1 t).1 (hG.2.1 t).2.1
  exact ⟨hp.1,hp.2,hlim t,(WienerPositiveRadiusGeometry.order_second_order (1/64) (zτ t)).1,
    WienerPositiveRadiusGeometry.same_radial_coefficients (by norm_num : (0:ℝ)≤1/64) (zτ t)
      ((hlim t).trans (by norm_num))⟩

end EulerLean.Patch.WienerLocalC1Evolution
