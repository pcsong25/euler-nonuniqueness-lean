/-
The full source-data-only local normal-contour equation from a NONZERO
real high initial graph at an arbitrary available analytic radius kappa.
Actual nonzero-initial C1 construction supplies SAME coefficient/centroid
paths and all finite/order-two/margin/derivative certificates. True radius
and selected-chart compatibility identify the actual reduced jet, then
the proved physical flux tangency reconstructs FULL normal velocity at
EVERY angle. The initial graph keeps exactly its physical coefficients
under restriction to kappa/32, and both paths are globally continuous.
No initial disk, larger strip, desired coefficient/normal equation,
centroid orbit, local stream or transport oracle is supplied. This is a
local contour construction; matching an existing patch on overlap and
uniform analytic continuation remain separate obligations, PDF86--87.
-/
import EulerLean.Patch.WienerLocalNormalEvolution
import EulerLean.Patch.WienerInitialLocalC1Evolution

noncomputable section
namespace EulerLean.Patch.WienerInitialLocalNormalEvolution
open Set Filter Metric MeasureTheory Euler CircularMultiplier WeightedWienerSpace WienerProjections
open WienerRadiusRestriction WienerChartRadiusCompatibility WienerGalerkinLimitGeometry WienerTimeCompactness
open WienerGalerkinTimeDynamics WienerGalerkinActualRhsLimit WienerChartProfileConvergence
open WienerAreaChartGeometry FourierRadialConstraints
open scoped Topology BoundedContinuousFunction ContDiff
local notation "E" => Space ℤ
variable {κ:ℝ}
local notation "ρ" => (κ/32:ℝ)
local notation "σ" => (κ/8:ℝ)

theorem exists_local_evolution (ε : ℝ) (hκ:0<κ) (hκq:κ≤1/4)
    (g₀:E) (hReal:WienerReality.reality g₀=g₀) (hHigh:low g₀=0) {P : ℝ} (hP : 0<P)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 P ×ˢ S))
    (hDV : ∀t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀t∈Icc 0 P,∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀t∈Icc 0 P,∀x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η : ℝ} (hr : 0<r) (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀c∈closedBall b r,closedBall c R⊆S)
    (hA : ∀t∈Icc 0 P,∀x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4)
    (hInitialSmall:‖g₀‖≤min (r/8) (1/1024:ℝ)/8) :
    ∃T>0,η^2*T≤P ∧ ∃g:ℝ→E,∃c:ℝ→Plane,
      ContDiffOn ℝ 1 g (Ioo 0 T) ∧ Continuous g ∧ Continuous c ∧
      g 0=radiusOperator (show ρ≤κ from div_le_self hκ.le (by norm_num)) 1 g₀ ∧ c 0=b ∧
      (∀t∈Icc 0 T,WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/1024 ∧
        Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g t) m‖) ∧ ‖c t-b‖<r) ∧
      ∀t∈Ioo 0 T,
        HasDerivAt c (η • RadialExteriorOperator.mean η (V (η^2*t)) (c t) (radialCoefficients (show 0≤ρ from div_nonneg hκ.le (by norm_num)) (g t))) t ∧
        ∀θ:ℝ,HasDerivAt (fun s=>WienerRadialChart.radius (show 0≤ρ from div_nonneg hκ.le (by norm_num))
            (WienerAreaChart.coordinate (show 0≤ρ from div_nonneg hκ.le (by norm_num)) (g s)) θ)
          (inner ℝ
            (RadialNormalProjection.normal (profile (radialCoefficients (show 0≤ρ from div_nonneg hκ.le (by norm_num)) (g t)) θ)
              (deriv (profile (radialCoefficients (show 0≤ρ from div_nonneg hκ.le (by norm_num)) (g t))) θ) (kernelCircle 1 θ))
            (RadialCanonicalFlux.velocity ε (profile (radialCoefficients (show 0≤ρ from div_nonneg hκ.le (by norm_num)) (g t)))
              (RadialDomain.contour (profile (radialCoefficients (show 0≤ρ from div_nonneg hκ.le (by norm_num)) (g t))) θ)+
              η • V (η^2*t) (c t+η • RadialDomain.contour (profile (radialCoefficients (show 0≤ρ from div_nonneg hκ.le (by norm_num)) (g t))) θ)-
              RadialExteriorOperator.mean η (V (η^2*t)) (c t) (radialCoefficients (show 0≤ρ from div_nonneg hκ.le (by norm_num)) (g t)))) t := by
  obtain ⟨T,hT,hTP,z,c,Q,_,hrest⟩ := WienerInitialLocalC1Evolution.exists_local_evolution ε hκ hκq g₀ hReal hHigh hP hS hconv
    hV hDV hdiv hcurl hr hR hA0 hballs hA hη hηR hInitialSmall
  dsimp only at hrest
  obtain ⟨hGC,hfC,_,hg0,hc0,hgood,hQ,hHD⟩ := hrest
  let G (s:Time T) := WienerOrderRestriction.operator σ 1 (z s)
  let w (s:Time T) := radiusOperator (show ρ≤σ from (div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)).le) 1 (G s)
  let g : ℝ→E := extension hT.le w
  let C : ℝ→Plane := extension hT.le (c:Time T→Plane)
  have hC : Continuous C := continuous_extension hT.le c.continuous
  have hgc : Continuous g := continuous_extension hT.le
    ((radiusOperator (show ρ≤σ from (div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)).le) 1).continuous.comp hGC)
  have hC0 : C 0=b := by
    rw [show C 0=c ⟨0,le_rfl,hT.le⟩ from extension_eq hT.le _ ⟨le_rfl,hT.le⟩]
    exact hc0
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp hC.continuousAt r hr
  let τ := min (T/2) (δ/2)
  have hτ : 0<τ := lt_min (half_pos hT) (half_pos hδ)
  have hτT : τ<T := (min_le_left _ _).trans_lt (half_lt_self hT)
  have hτδ : τ<δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hcball (t:ℝ) (ht:t∈Icc 0 τ) : ‖C t-b‖<r := by
    have hd : dist t 0<δ := by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1];exact ht.2.trans_lt hτδ
    have hh := hclose hd
    simpa only [hC0,dist_eq_norm] using hh
  have hw (s:Time T) : WienerReality.reality (w s)=w s ∧ low (w s)=0 ∧ ‖w s‖≤1/1024 ∧
      Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (w s) m‖) := by
    have hs := hgood s
    exact ⟨preserves_reality (show ρ≤σ from (div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)).le) (G s) hs.1,
      preserves_high (show ρ≤σ from (div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)).le) (G s) hs.2.1,
      (norm_radius_le (show ρ≤σ from (div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)).le) (G s)).trans hs.2.2.1,
      WienerNormalRateRadius.second_order (show ρ≤σ from (div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)).le) (z s)⟩
  have hgl : ∀s:ℝ,low (g s)=0 := fun s=>(hw (projIcc 0 T hT.le s)).2.1
  have hI : Ioo (0:ℝ) τ⊆Ioo 0 T := fun t ht=>⟨ht.1,ht.2.trans hτT⟩
  refine ⟨τ,hτ,(mul_le_mul_of_nonneg_left hτT.le (sq_nonneg η)).trans hTP,g,C,hfC.mono hI,hgc,hC,?_,hC0,?_,?_⟩
  · rw [show g 0=w ⟨0,le_rfl,hT.le⟩ from extension_eq hT.le _ ⟨le_rfl,hT.le⟩]
    change radiusOperator _ 1 (G ⟨0,le_rfl,hT.le⟩)=_
    rw [show G ⟨0,le_rfl,hT.le⟩=radiusOperator
      (show σ≤κ from div_le_self hκ.le (by norm_num)) 1 g₀ from hg0]
    apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
    simp only [physical_coefficients_radiusOperator]
  · intro t ht
    have hd := hw (projIcc 0 T hT.le t)
    exact ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2,hcball t ht⟩
  · intro t ht
    have htT := hI ht
    let a : Time T := ⟨t,Ioo_subset_Icc_self htT⟩
    have hgAt : g t=w a := extension_eq hT.le _ (Ioo_subset_Icc_self htT)
    have hcAt : C t=c a := extension_eq hT.le _ (Ioo_subset_Icc_self htT)
    have htime : η^2*t∈Icc (0:ℝ) P :=
      ⟨mul_nonneg (sq_nonneg η) htT.1.le,(mul_le_mul_of_nonneg_left htT.2.le (sq_nonneg η)).trans hTP⟩
    have hb : closedBall (C t) R⊆S := hballs _ (mem_closedBall_iff_norm.mpr (hcball t (Ioo_subset_Icc_self ht)).le)
    have hsphere : ∀x∈sphere (C t) R,‖fderiv ℝ (V (η^2*t)) x‖≤A :=
      fun x hx=>hA _ htime _ (hb (sphere_subset_closedBall hx))
    have hrad : radialCoefficients (show 0≤ρ from div_nonneg hκ.le (by norm_num)) (g t)=
        radialCoefficients (by norm_num : (0:ℝ)≤0) (toBase (show 0≤σ from div_nonneg hκ.le (by norm_num)) (z a)) := by
      rw [hgAt]
      exact (physical_radial_coefficients
        (show 0≤ρ from div_nonneg hκ.le (by norm_num))
        (show 0≤σ from div_nonneg hκ.le (by norm_num)) (show ρ≤σ from (div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)).le) (G a)
        ((hgood a).2.2.1.trans (by norm_num))).trans (hgood a).2.2.2.2.symm
    have hcent := (hHD t htT).2
    change HasDerivAt C (centerField (show 0≤σ from div_nonneg hκ.le (by norm_num)) η V z c a) t at hcent
    have hcent' : HasDerivAt C (η • RadialExteriorOperator.mean η (V (η^2*t)) (C t)
        (radialCoefficients (show 0≤ρ from div_nonneg hκ.le (by norm_num)) (g t))) t := by
      simpa only [centerField,hrad,hcAt] using hcent
    refine ⟨hcent',?_⟩
    intro θ
    apply WienerNormalTimeIdentification.hasDerivAt_normal_velocity (show 0≤ρ from div_nonneg hκ.le (by norm_num)) (by linarith : ρ≤1/4)
      (g:=g) (g':=Q a) (t:=t)
      (hHD t htT).1
      (by rw [hgAt];exact (hw a).2.2.1.trans_lt (by norm_num)) hgl
      (by rw [hgAt];exact (hw a).1) (by rw [hgAt];exact (hw a).2.2.2)
      hS (hDV _ htime) (hdiv _ htime) (hcurl _ htime) hR hb hsphere hη hηR ε ?_ θ
    intro m
    rw [hgAt,hcAt]
    have hq := congrFun (hQ a) m
    exact hq.trans (WienerNormalRateRadius.rhs_compatible (show 0≤ρ from div_nonneg hκ.le (by norm_num)) (show 0≤σ from div_nonneg hκ.le (by norm_num))
      (show ρ≤σ from (div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)).le) (by linarith : ρ≤1/4) (z a) ((hgood a).2.2.1.trans (by norm_num))
      (hgood a).2.1 (hgood a).1 hS (hDV _ htime) (hdiv _ htime) (hcurl _ htime)
      hR (by simpa only [hcAt] using hb) (by simpa only [hcAt] using hsphere) hη hηR ε m).symm


end EulerLean.Patch.WienerInitialLocalNormalEvolution
