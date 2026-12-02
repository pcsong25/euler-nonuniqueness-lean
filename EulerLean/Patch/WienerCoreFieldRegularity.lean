/-
The actual SAME small real high-mode area chart supplies every radial
probability-profile premise of the qualitative core-field construction.
Its analytic selected radial-state map and genuine angular evaluation
give joint profile continuity from the original coefficient path,
including physical endpoints. Unit mass and uniform radius bounds are
actual chart conclusions. Thus the literal core field and literal mean
have genuine continuous representatives and finite uniform speed/Osgood
bounds before any patch transport is asserted.

The compact smooth stream is PHYSICAL. The clock and moving center need
only be continuous. No moving-frame smooth stream, density path, current
norm, core-field estimate, prescribed mean or transport is assumed.
-/
import EulerLean.Patch.WienerOsgoodBoundaryImage
import EulerLean.Patch.RadialCoreFieldRegularity

noncomputable section
namespace EulerLean.Patch.WienerCoreFieldRegularity
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections WienerAreaChart
open WienerChartProfileConvergence WienerAreaChartAnalytic WienerAreaChartGeometry
open scoped Topology ContDiff
local notation "E" => Space ℤ

theorem continuous_radius {A:Type*} [TopologicalSpace A] {ρ:ℝ} (hρ:0<ρ)
    {g:A→E} (hg:Continuous g) (hsmall:∀a,‖g a‖<1/64):
    Continuous (fun p:A×ℝ=>WienerRadialChart.radius hρ.le (coordinate hρ.le (g p.1)) p.2) := by
  have hr:Continuous (fun a:A=>radialState hρ.le (g a)):=
    continuous_iff_continuousAt.mpr (fun a=>
      (contDiffAt_radialState hρ.le (g a) (hsmall a)).continuousAt.comp hg.continuousAt)
  have hp:Continuous (fun p:A×ℝ=>(radialState hρ.le (g p.1),p.2)):=
    (hr.comp continuous_fst).prodMk continuous_snd
  have hh:=(WienerJointAngularEvaluation.contDiff_joint hρ).continuous.comp hp
  have he:=(continuous_const:Continuous (fun _:A×ℝ=>(1:ℝ))).add (Complex.continuous_re.comp hh)
  apply he.congr
  intro p
  exact (WienerJointRadius.radius_eq_reconstruction hρ.le (g p.1) p.2).symm

theorem core_properties {A:Type*} [TopologicalSpace A] [FirstCountableTopology A]
    {ρ:ℝ} (hρ:0<ρ) {g:A→E} (hg:Continuous g)
    (hsmall:∀a,‖g a‖≤1/1024) (hreal:∀a,WienerReality.reality (g a)=g a)
    (hhigh:∀a,low (g a)=0)
    {P:ℝ×Plane→ℝ} (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P)
    {clock:A→ℝ} {c:A→Plane} (hclock:Continuous clock) (hc:Continuous c)
    {η:ℝ} (hη:0<η) (ε:ℝ):
    let R:=fun a θ=>WienerRadialChart.radius hρ.le (coordinate hρ.le (g a)) θ
    let G:=RadialCoreFieldRegularity.regular η P clock c
    Continuous (RadialPatchMeanContinuity.mean R G) ∧
    Continuous (fun p:A×Plane=>RadialCoreFieldRegularity.field ε R G p.1 p.2) ∧
    ∃U≥0,∃C≥0,(∀a y,‖RadialCoreFieldRegularity.field ε R G a y‖≤U) ∧
      (∀a,‖RadialPatchMeanContinuity.mean R G a‖≤U) ∧
      ∀Ao:ℝ,1≤Ao→∀a x y,‖x-y‖≤Ao→
        ‖RadialCoreFieldRegularity.field ε R G a x-RadialCoreFieldRegularity.field ε R G a y‖≤
          C*Osgood.osgoodModulus Ao ‖x-y‖ := by
  let R:=fun a θ=>WienerRadialChart.radius hρ.le (coordinate hρ.le (g a)) θ
  have hs (a:A):‖g a‖≤1/64:=(hsmall a).trans (by norm_num)
  have hR:Continuous (Function.uncurry R):=continuous_radius hρ hg
    (fun a=>(hsmall a).trans_lt (by norm_num))
  have hRhi (a:A) (θ:ℝ):R a θ≤2:=(WienerRadiusGeometry.radius_bounds hρ.le (g a) (hs a) θ).2
  have hMass (a:A):(∫y:Plane,RadialAreaCentroid.density (R a) y)=1:=
    (WienerAreaChartGeometry.unit_mass hρ.le (g a) (hs a) (hhigh a) (hreal a)).2
  exact RadialCoreFieldRegularity.compact_stream_properties hR hRhi hMass hP hcP hclock hc hη ε

end EulerLean.Patch.WienerCoreFieldRegularity
