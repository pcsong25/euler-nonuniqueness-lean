/-
Actual local radial-profile time derivatives from source data only,
PDF85-86. The SAME positive-radius coefficient/centroid evolution is
used throughout. Genuine radius restriction and chart uniqueness retain
the SAME physical unit-mass centered patch. Its literal radius has an
actual time derivative at every angular point, obtained by the proved
Banach chain. The centroid derivative is its actual patch-average mean.
The equality with the full physical normal velocity, contour transport
and identification with a prescribed patch remain separate obligations.
-/
import EulerLean.Patch.WienerRadialTimeChain

noncomputable section
namespace EulerLean.Patch.WienerLocalRadialEvolution
open Set Filter Metric MeasureTheory Euler CircularMultiplier WeightedWienerSpace WienerProjections
open WienerAreaChart WienerAreaChartGeometry WienerChartRadiusCompatibility WienerRadiusRestriction
open WienerGalerkinLimitGeometry WienerGalerkinActualRhsLimit WienerGalerkinTimeDynamics WienerTimeCompactness
open scoped Topology BoundedContinuousFunction
local notation "E" => Space ℤ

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
    ∃ (T : ℝ) (hT : 0<T),η^2*T≤P ∧ ∃ z : Time T →ᵇ E,∃ c : Time T →ᵇ Plane,∃ Q : Time T → E,
      let g (t : Time T) := radiusOperator (by norm_num : (1/256:ℝ)≤1/64) 1
        (WienerOrderRestriction.operator (1/64) 1 (z t))
      let radius (t : Time T) := WienerRadialChart.radius (by norm_num : (0:ℝ)≤1/256)
        (coordinate (by norm_num : (0:ℝ)≤1/256) (g t))
      Continuous g ∧ g ⟨0,le_rfl,hT.le⟩=0 ∧ c ⟨0,le_rfl,hT.le⟩=b ∧
      (∀ t,WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/1024 ∧
        ContDiff ℝ 1 (radius t) ∧ Function.Periodic (radius t) (2*Real.pi) ∧ (∀ θ,0<radius t θ) ∧
        Integrable (RadialAreaCentroid.density (radius t)) volume ∧ (∫ y,RadialAreaCentroid.density (radius t) y)=1 ∧
        Integrable (fun y:Plane => RadialAreaCentroid.density (radius t) y • y) volume ∧
          (∫ y:Plane,RadialAreaCentroid.density (radius t) y • y)=0) ∧
      (∀ t,coefficients (weight (1/256) 1) (Q t)=fun m =>
        modeField (by norm_num : (0:ℝ)≤1/64) η ε V z c m t) ∧
      ∀ t (ht : t∈Ioo (0:ℝ) T),
        HasDerivAt (extension hT.le g) (Q ⟨t,Ioo_subset_Icc_self ht⟩) t ∧
        (∀ θ,HasDerivAt (extension hT.le (fun s:Time T => radius s θ))
          ((WienerAngularEvaluation.evaluation (weight (1/256) 1)
            (one_le_weight (by norm_num : (0:ℝ)≤1/256) 1) (θ:AddCircle (2*Real.pi))
              (WienerAreaChartAnalytic.shapeDifferential (by norm_num : (0:ℝ)≤1/256)
                (coordinate (by norm_num : (0:ℝ)≤1/256) (g ⟨t,Ioo_subset_Icc_self ht⟩))
                (fderiv ℂ (coordinate (by norm_num : (0:ℝ)≤1/256)) (g ⟨t,Ioo_subset_Icc_self ht⟩)
                  (Q ⟨t,Ioo_subset_Icc_self ht⟩)))).re) t) ∧
        HasDerivAt (extension hT.le (c:Time T → Plane))
          (η • RadialExteriorOperator.mean η (V (η^2*t)) (c ⟨t,Ioo_subset_Icc_self ht⟩)
            (radialCoefficients (by norm_num : (0:ℝ)≤1/256) (g ⟨t,Ioo_subset_Icc_self ht⟩))) t := by
  obtain ⟨T,hT,hTP,z,c,Q,hC,hzero,hc0,hgeom,hQ,hD⟩ :=
    WienerLocalBanachEvolution.exists_local_evolution ε hP hS hconv hV hDV hdiv hcurl hr hR hA0 hballs hA hη hηR
  let g (t : Time T) := radiusOperator (by norm_num : (1/256:ℝ)≤1/64) 1
    (WienerOrderRestriction.operator (1/64) 1 (z t))
  have hg (t : Time T) : ‖g t‖≤1/1024 :=
    (norm_radius_le (by norm_num : (1/256:ℝ)≤1/64) _).trans (hgeom t).2.2.1
  have hsmall (t : Time T) : ‖g t‖≤1/64 := (hg t).trans (by norm_num)
  have hco (t : Time T) : radialCoefficients (by norm_num : (0:ℝ)≤0)
      (toBase (by norm_num : (0:ℝ)≤1/64) (z t))=
      radialCoefficients (by norm_num : (0:ℝ)≤1/256) (g t) :=
    (hgeom t).2.2.2.2 |>.trans ((physical_radial_coefficients (by norm_num : (0:ℝ)≤1/256)
      (by norm_num : (0:ℝ)≤1/64) (by norm_num : (1/256:ℝ)≤1/64) _
      ((hgeom t).2.2.1.trans (by norm_num))).symm)
  refine ⟨T,hT,hTP,z,c,Q,(radiusOperator (by norm_num : (1/256:ℝ)≤1/64) 1).continuous.comp hC,
    ?_,hc0,?_,hQ,?_⟩
  · simpa only [map_zero] using congrArg (radiusOperator (by norm_num : (1/256:ℝ)≤1/64) 1) hzero
  · intro t
    have hr := preserves_reality (by norm_num : (1/256:ℝ)≤1/64) _ (hgeom t).1
    have hl := preserves_high (by norm_num : (1/256:ℝ)≤1/64) _ (hgeom t).2.1
    have hm := unit_mass (by norm_num : (0:ℝ)≤1/256) (g t) (hsmall t) hl hr
    have hc := centered (by norm_num : (0:ℝ)≤1/256) (g t) (hsmall t) hl hr
    exact ⟨hr,hl,hg t,contDiff_one_radius (by norm_num : (0:ℝ)≤1/256) _,
      periodic_radius (by norm_num : (0:ℝ)≤1/256) _,radius_positive (by norm_num : (0:ℝ)≤1/256) _ (hsmall t),
      hm.1,hm.2,hc.1,hc.2⟩
  · intro t ht
    have htcc := Ioo_subset_Icc_self ht
    refine ⟨(hD t ht).1,?_,?_⟩
    · intro θ
      have hs : ‖extension hT.le g t‖<1/64 := by
        rw [extension_eq hT.le g htcc]
        exact (hg ⟨t,htcc⟩).trans_lt (by norm_num)
      have hd : HasDerivAt (extension hT.le g) (Q ⟨t,htcc⟩) t := (hD t ht).1
      have hh := WienerRadialTimeChain.hasDerivAt_physical_radius (by norm_num : (0:ℝ)≤1/256)
        (f:=extension hT.le g) hd hs θ
      simpa only [extension_eq hT.le g htcc] using! hh
    · simpa only [centerField,hco] using (hD t ht).2

end EulerLean.Patch.WienerLocalRadialEvolution
