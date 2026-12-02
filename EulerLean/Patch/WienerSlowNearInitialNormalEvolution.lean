/-
Actual nonzero source-only normal evolution at ANY target below the
available initial strip, retaining SAME small slope and moving norm.
The slow-near C1 constructor calls the finite producer ONCE and recovers
true Banach jets by strict gaps. Normal compatibility then supplies the
full physical normal equation, without selecting a second shape/center.
The final prefix explicitly keeps rho<kappa-v*t, and genuine summability
at the literal moving radius precedes its min(initial+B*t,eStop) bound.
With eStop proportional to eta squared the exported exact slope is also
proportional to eta squared. No uniform local lifespan, material budget
along finite approximants, transport, overlap or continuation is claimed.
Source PDF86--87. Closed-time values and open-time jets are distinguished.
-/
import EulerLean.Patch.WienerInitialLocalNormalEvolution
import EulerLean.Patch.WienerSlowNearInitialC1Evolution

noncomputable section
namespace EulerLean.Patch.WienerSlowNearInitialNormalEvolution
open Set Filter Metric MeasureTheory Euler CircularMultiplier WeightedWienerSpace WienerProjections
open WienerRadiusRestriction WienerChartRadiusCompatibility WienerGalerkinLimitGeometry WienerTimeCompactness
open WienerGalerkinTimeDynamics WienerGalerkinActualRhsLimit WienerChartProfileConvergence
open WienerAreaChartGeometry FourierRadialConstraints
open scoped Topology BoundedContinuousFunction ContDiff
local notation "E"=>Space ℤ
variable {ρ κ:ℝ}

theorem exists_local_evolution (ε : ℝ) (hρ:0<ρ) (hrk:ρ<κ) (hκq:κ≤1/4)
    (g₀:E) (hReal:WienerReality.reality g₀=g₀) (hHigh:low g₀=0) {P : ℝ} (hP : 0<P)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 P ×ˢ S))
    (hDV : ∀t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀t∈Icc 0 P,∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀t∈Icc 0 P,∀x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η eStop : ℝ} (hr : 0<r) (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀c∈closedBall b r,closedBall c R⊆S)
    (hA : ∀t∈Icc 0 P,∀x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4)
    (hStop0:0<eStop) (hStopCap:eStop≤min (r/8) (1/1024:ℝ))
    (hInitialSmall:‖g₀‖≤eStop/8) :
    ∃T>0,η^2*T≤P ∧ ∃v>0,
      v=(3/2:ℝ)*(32768*|ε| *eStop+2000*A*η^2)+eStop ∧
      (∀t∈Icc (0:ℝ) T,ρ<κ-v*t ∧ κ-v*t≤κ) ∧ ∃g:ℝ→E,∃c:ℝ→Plane,
      ContDiffOn ℝ 1 g (Ioo 0 T) ∧ Continuous g ∧ Continuous c ∧
      g 0=radiusOperator hrk.le 1 g₀ ∧ c 0=b ∧
      (∀t∈Icc 0 T,WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/1024 ∧
        Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g t) m‖) ∧ ‖c t-b‖<r) ∧
      (∀t∈Icc (0:ℝ) T,Summable (fun m=>weight (κ-v*t) 1 m*
          ‖coefficients (weight ρ 1) (g t) m‖) ∧
        wienerNorm (κ-v*t) 1 (coefficients (weight ρ 1) (g t))≤
          min (‖g₀‖+2000*A*η^2*t) eStop) ∧
      ∀t∈Ioo 0 T,
        HasDerivAt c (η • RadialExteriorOperator.mean η (V (η^2*t)) (c t) (radialCoefficients hρ.le (g t))) t ∧
        ∀θ:ℝ,HasDerivAt (fun s=>WienerRadialChart.radius hρ.le
            (WienerAreaChart.coordinate hρ.le (g s)) θ)
          (inner ℝ
            (RadialNormalProjection.normal (profile (radialCoefficients hρ.le (g t)) θ)
              (deriv (profile (radialCoefficients hρ.le (g t))) θ) (kernelCircle 1 θ))
            (RadialCanonicalFlux.velocity ε (profile (radialCoefficients hρ.le (g t)))
              (RadialDomain.contour (profile (radialCoefficients hρ.le (g t))) θ)+
              η • V (η^2*t) (c t+η • RadialDomain.contour (profile (radialCoefficients hρ.le (g t))) θ)-
              RadialExteriorOperator.mean η (V (η^2*t)) (c t) (radialCoefficients hρ.le (g t)))) t := by
  obtain ⟨T,hT,hTP,v,hv,hSpeed,hStrip,θ,hrt,htk,z,c,Q,_,hrest⟩ := WienerSlowNearInitialC1Evolution.exists_local_evolution ε hρ hrk hκq g₀ hReal hHigh hP hS hconv
    hV hDV hdiv hcurl hr hR hA0 hballs hA hη hηR hStop0 hStopCap hInitialSmall
  dsimp only at hrest
  obtain ⟨hGC,hfC,_,hg0,hc0,hgood,hMoving,hQ,hHD⟩ := hrest
  let G (s:Time T) := WienerOrderRestriction.operator θ 1 (z s)
  let w (s:Time T) := radiusOperator hrt.le 1 (G s)
  let g : ℝ→E := extension hT.le w
  let C : ℝ→Plane := extension hT.le (c:Time T→Plane)
  have hC : Continuous C := continuous_extension hT.le c.continuous
  have hgc : Continuous g := continuous_extension hT.le
    ((radiusOperator hrt.le 1).continuous.comp hGC)
  have hC0 : C 0=b := by
    rw [show C 0=c ⟨0,le_rfl,hT.le⟩ from extension_eq hT.le _ ⟨le_rfl,hT.le⟩]
    exact hc0
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp hC.continuousAt r hr
  let τ := min (min (T/2) (δ/2)) ((κ-ρ)/(2*v))
  have hτ : 0<τ := lt_min (lt_min (half_pos hT) (half_pos hδ)) (by positivity)
  have hτT : τ<T := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hT)
  have hτδ : τ<δ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have hMovingGap (t:ℝ) (ht:t∈Icc (0:ℝ) τ):ρ<κ-v*t ∧ κ-v*t≤κ:=by
    have hτBound:τ≤(κ-ρ)/(2*v):=min_le_right _ _
    have hh:=(le_div_iff₀ (by positivity : 0<2*v)).mp hτBound
    have hvt:=mul_le_mul_of_nonneg_left ht.2 hv.le
    have hnt:=mul_nonneg hv.le ht.1
    constructor <;> nlinarith only [hh,hvt,hnt,hrk]
  have hcball (t:ℝ) (ht:t∈Icc 0 τ) : ‖C t-b‖<r := by
    have hd : dist t 0<δ := by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1];exact ht.2.trans_lt hτδ
    have hh := hclose hd
    simpa only [hC0,dist_eq_norm] using hh
  have hw (s:Time T) : WienerReality.reality (w s)=w s ∧ low (w s)=0 ∧ ‖w s‖≤1/1024 ∧
      Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (w s) m‖) := by
    have hs := hgood s
    exact ⟨preserves_reality hrt.le (G s) hs.1,
      preserves_high hrt.le (G s) hs.2.1,
      (norm_radius_le hrt.le (G s)).trans hs.2.2.1,
      WienerNormalRateRadius.second_order hrt.le (z s)⟩
  have hgl : ∀s:ℝ,low (g s)=0 := fun s=>(hw (projIcc 0 T hT.le s)).2.1
  have hI : Ioo (0:ℝ) τ⊆Ioo 0 T := fun t ht=>⟨ht.1,ht.2.trans hτT⟩
  refine ⟨τ,hτ,(mul_le_mul_of_nonneg_left hτT.le (sq_nonneg η)).trans hTP,v,hv,hSpeed,hMovingGap,g,C,hfC.mono hI,hgc,hC,?_,hC0,?_,?_,?_⟩
  · rw [show g 0=w ⟨0,le_rfl,hT.le⟩ from extension_eq hT.le _ ⟨le_rfl,hT.le⟩]
    change radiusOperator _ 1 (G ⟨0,le_rfl,hT.le⟩)=_
    rw [show G ⟨0,le_rfl,hT.le⟩=radiusOperator
      htk.le 1 g₀ from hg0]
    apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
    simp only [physical_coefficients_radiusOperator]
  · intro t ht
    have hd := hw (projIcc 0 T hT.le t)
    exact ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2,hcball t ht⟩
  · intro t ht
    let a:Time T:=⟨t,ht.1,ht.2.trans hτT.le⟩
    rw [show g t=w a from extension_eq hT.le _ a.property,
      show coefficients (weight ρ 1) (w a)=coefficients (weight θ 1) (G a) from
        physical_coefficients_radiusOperator hrt.le 1 (G a)]
    exact hMoving a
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
    have hrad : radialCoefficients hρ.le (g t)=
        radialCoefficients (by norm_num : (0:ℝ)≤0) (toBase (hρ.trans hrt).le (z a)) := by
      rw [hgAt]
      exact (physical_radial_coefficients
        hρ.le
        (hρ.trans hrt).le hrt.le (G a)
        ((hgood a).2.2.1.trans (by norm_num))).trans (hgood a).2.2.2.2.symm
    have hcent := (hHD t htT).2
    change HasDerivAt C (centerField (hρ.trans hrt).le η V z c a) t at hcent
    have hcent' : HasDerivAt C (η • RadialExteriorOperator.mean η (V (η^2*t)) (C t)
        (radialCoefficients hρ.le (g t))) t := by
      simpa only [centerField,hrad,hcAt] using hcent
    refine ⟨hcent',?_⟩
    intro θ
    apply WienerNormalTimeIdentification.hasDerivAt_normal_velocity hρ.le (by linarith : ρ≤1/4)
      (g:=g) (g':=Q a) (t:=t)
      (hHD t htT).1
      (by rw [hgAt];exact (hw a).2.2.1.trans_lt (by norm_num)) hgl
      (by rw [hgAt];exact (hw a).1) (by rw [hgAt];exact (hw a).2.2.2)
      hS (hDV _ htime) (hdiv _ htime) (hcurl _ htime) hR hb hsphere hη hηR ε ?_ θ
    intro m
    rw [hgAt,hcAt]
    have hq := congrFun (hQ a) m
    exact hq.trans (WienerNormalRateRadius.rhs_compatible hρ.le (hρ.trans hrt).le
      hrt.le (by linarith : ρ≤1/4) (z a) ((hgood a).2.2.1.trans (by norm_num))
      (hgood a).2.1 (hgood a).1 hS (hDV _ htime) (hdiv _ htime) (hcurl _ htime)
      hR (by simpa only [hcAt] using hb) (by simpa only [hcAt] using hsphere) hη hηR ε m).symm



end EulerLean.Patch.WienerSlowNearInitialNormalEvolution
