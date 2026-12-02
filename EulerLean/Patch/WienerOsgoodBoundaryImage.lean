/-
Actual small Wiener-chart geometry discharges the radial regularity and
spatial-bound hypotheses of the boundary characteristic construction.
Closed-time coefficient continuity gives genuine joint radius continuity;
the analytic selected chart and true angular evaluation give joint C1
regularity on the interior. Both actual partials are identified from
genuine one-variable jets before the full normal equation is used.

The plane field's qualitative Osgood data and the true radius time jets
remain explicit inputs to this adapter. The source local evolution proves
those jets; the prescribed canonical auxiliary-field construction supplies
the field data. No boundary-image, angular-flow, radius-geometry or density
transport conclusion is assumed.
-/
import EulerLean.Patch.WienerRadiusGeometry
import EulerLean.Patch.RadialOsgoodBoundaryTransport

noncomputable section
namespace EulerLean.Patch.WienerOsgoodBoundaryImage
open Set Filter Metric Euler WeightedWienerSpace WienerProjections WienerAreaChart
open WienerChartProfileConvergence WienerAreaChartAnalytic WienerAreaChartGeometry
open scoped Topology ContDiff
local notation "E" => Space ℤ

theorem continuousOn_radius {ρ:ℝ} (hρ:0<ρ) {s:Set ℝ} {g:ℝ→E}
    (hg:ContinuousOn g s) (hsmall:∀t∈s,‖g t‖<1/64) :
    ContinuousOn (fun p:ℝ×ℝ=>WienerRadialChart.radius hρ.le (coordinate hρ.le (g p.1)) p.2)
      (s ×ˢ univ) := by
  have hr : ContinuousOn (fun t=>radialState hρ.le (g t)) s := fun t ht=>
    (contDiffAt_radialState hρ.le (g t) (hsmall t ht)).continuousAt.comp_continuousWithinAt (hg t ht)
  have hr' : ContinuousOn (fun p:ℝ×ℝ=>radialState hρ.le (g p.1)) (s ×ˢ univ) :=
    hr.comp continuous_fst.continuousOn (fun _ hp=>hp.1)
  have hp := hr'.prodMk (continuous_snd.continuousOn :
    ContinuousOn (Prod.snd:ℝ×ℝ→ℝ) (s ×ˢ univ))
  have hh := ((WienerJointAngularEvaluation.contDiff_joint hρ).continuous.comp_continuousOn hp)
  have he := (continuousOn_const : ContinuousOn (fun _:ℝ×ℝ=>(1:ℝ)) (s ×ˢ univ)).add
    (Complex.continuous_re.comp_continuousOn hh)
  apply he.congr
  intro p _
  exact WienerJointRadius.radius_eq_reconstruction hρ.le (g p.1) p.2

theorem boundary_image {ρ T U A C:ℝ} (hρ:0<ρ) {g:ℝ→E} {W:ℝ→Plane→Plane}
    (hT:0<T) (hU:0≤U) (hA:0<A) (hC:0≤C) (hRange:1+4*U*T≤A)
    (hW:ContinuousOn (Function.uncurry W) (Icc 0 T ×ˢ univ))
    (hSpeed:∀t∈Icc (0:ℝ) T,∀x,‖W t x‖≤U)
    (hMod:∀t∈Icc (0:ℝ) T,∀x y,‖x-y‖≤3*A→
      ‖W t x-W t y‖≤C*Osgood.osgoodModulus (3*A) ‖x-y‖)
    (hg:ContinuousOn g (Icc 0 T)) (hgC1:ContDiffOn ℝ 1 g (Ioo 0 T))
    (hsmall:∀t∈Icc (0:ℝ) T,‖g t‖<1/64)
    (hNormal:∀t∈Ioo (0:ℝ) T,∀θ,HasDerivAt
      (fun s=>WienerRadialChart.radius hρ.le (coordinate hρ.le (g s)) θ)
      (inner ℝ (RadialNormalProjection.normal
        (WienerRadialChart.radius hρ.le (coordinate hρ.le (g t)) θ)
        (deriv (WienerRadialChart.radius hρ.le (coordinate hρ.le (g t))) θ) (kernelCircle 1 θ))
        (W t (RadialDomain.contour (WienerRadialChart.radius hρ.le (coordinate hρ.le (g t))) θ))) t) :
    ∀t∈Icc (0:ℝ) T,
      IntervalContinuousFlow.forward T W t '' Set.range
        (RadialDomain.contour (WienerRadialChart.radius hρ.le (coordinate hρ.le (g 0))))=
      Set.range (RadialDomain.contour (WienerRadialChart.radius hρ.le (coordinate hρ.le (g t)))) := by
  let R : ℝ×ℝ→ℝ := fun p=>WienerRadialChart.radius hρ.le (coordinate hρ.le (g p.1)) p.2
  have hRC : ContinuousOn R (Icc 0 T ×ˢ univ) := continuousOn_radius hρ hg hsmall
  have hRC1 : ContDiffOn ℝ 1 R (Ioo 0 T ×ˢ univ) :=
    WienerJointRadius.contDiffOn_radius hρ hgC1 (fun t ht=>hsmall t (Ioo_subset_Icc_self ht))
  apply RadialOsgoodBoundaryTransport.boundary_image hT hU hA hC hRange hW hSpeed hMod hRC hRC1
    (fun t ht θ=>WienerRadiusGeometry.radius_bounds hρ.le (g t) (hsmall t ht).le θ)
    (fun t ht a b=>WienerRadiusGeometry.radius_lipschitz hρ.le (g t) (hsmall t ht).le a b)
  intro t ht θ
  have hD : HasFDerivAt R (fderiv ℝ R (t,θ)) (t,θ) :=
    ((hRC1.differentiableOn (by norm_num)) (t,θ) ⟨ht,mem_univ _⟩).differentiableAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ _⟩) |>.hasFDerivAt
  have hTime := WienerJointRadius.time_partial_eq hD (hNormal t ht θ)
  have hAngle := WienerJointRadius.angle_partial_eq hD
    (((WienerAreaChartGeometry.contDiff_one_radius hρ.le (g t)).differentiable (by norm_num) θ).hasDerivAt)
  rw [hTime,hAngle]
  rfl

end EulerLean.Patch.WienerOsgoodBoundaryImage
