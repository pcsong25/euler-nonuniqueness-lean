/-
Actual physical first moments of the SAME selected radial patch. Genuine
compact weighted integrability is proved before translation, the true
2D Haar dilation, finite integral splitting and Jacobian cancellation.
The selected chart's actual unit mass and zero first moment then give
that its literal physical probability centroid is exactly the current
center. No centroid identity, transport or centroid ODE is an input.
-/
import EulerLean.Patch.WienerPhysicalDensityFlow
import EulerLean.Patch.RadialPatchMeanContinuity

noncomputable section
namespace EulerLean.Patch.WienerPhysicalCentroid
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerAreaChart
open scoped Topology
local notation "E" => Space ℤ

theorem physical_carrier {η B:ℝ} (hη:0<η) {R:ℝ→ℝ} (hB:∀θ,R θ≤B) (c x:Plane)
    (hx:x∉Metric.closedBall c (η*B)) : TranslatedRadialDensityPath.density η c R x=0 := by
  have hz:η⁻¹ • (x-c)∉RadialDomain.domain R := by
    intro hd
    have hn:‖η⁻¹ • (x-c)‖≤B:=hd.le.trans (hB _)
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hη).le] at hn
    have hm:=mul_le_mul_of_nonneg_left hn hη.le
    rw [←mul_assoc,mul_inv_cancel₀ hη.ne',one_mul] at hm
    exact hx (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hm)
  simp only [TranslatedRadialDensityPath.density_eq,RadialAreaCentroid.density,
    indicator_of_notMem hz,mul_zero]

theorem weighted_affine {η:ℝ} (hη:0<η) {R:ℝ→ℝ} (hR:Continuous R)
    {B:ℝ} (hB:∀θ,R θ≤B) (c:Plane) {F:Plane→Plane} (hF:Continuous F):
    Integrable (fun x:Plane=>TranslatedRadialDensityPath.density η c R x • F x) volume ∧
    Integrable (fun y:Plane=>RadialAreaCentroid.density R y • F (c+η • y)) volume ∧
    (∫x:Plane,TranslatedRadialDensityPath.density η c R x • F x)=
      ∫y:Plane,RadialAreaCentroid.density R y • F (c+η • y) := by
  have hTop:=RadialExteriorOperator.memLp_density hR ⊤
  have hMP:MeasurePreserving (fun x:Plane=>x-c) volume volume:=by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure Plane) (-c)
  have hPhysTop:MemLp (TranslatedRadialDensityPath.density η c R) ⊤ volume:=
    (SpatialLpScaling.memLp_density (inv_pos.mpr hη) 1 hTop).comp_measurePreserving hMP
  have hI:=CenteredDensityEstimate.integrable_weighted hPhysTop
    (Eventually.of_forall (fun x hx=>physical_carrier hη hB c x hx)) hF.continuousOn
  have hComp:Continuous (fun y:Plane=>F (c+η • y)):=
    hF.comp ((continuous_const:Continuous (fun _:Plane=>c)).add (continuous_id.const_smul η))
  have hJ:=CenteredDensityEstimate.integrable_weighted hTop
    (Eventually.of_forall (fun y hy=>RadialPatchMeanContinuity.density_zero_outside hB hy)) hComp.continuousOn
  refine ⟨hI,hJ,?_⟩
  let H:Plane→Plane:=fun y=>RadialAreaCentroid.density R y • F (c+η • y)
  have hs: (∫z:Plane,RadialAreaCentroid.density R (η⁻¹ • z) • F (c+z))=
      (η⁻¹^2)⁻¹ • ∫y:Plane,H y := by
    have hh:=(volume:Measure Plane).integral_comp_smul_of_nonneg H η⁻¹ (hR:=(inv_pos.mpr hη).le)
    simpa only [Complex.finrank_real_complex,H,smul_smul,mul_inv_cancel₀ hη.ne',one_smul] using hh
  calc
    _ = ∫z:Plane,TranslatedRadialDensityPath.density η c R (c+z) • F (c+z) :=
      (integral_add_left_eq_self _ c).symm
    _ = ∫z:Plane,(η⁻¹^2) • (RadialAreaCentroid.density R (η⁻¹ • z) • F (c+z)) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun z=>by
        simp only [TranslatedRadialDensityPath.density_eq,add_sub_cancel_left,mul_smul])
    _ = (η⁻¹^2) • ((η⁻¹^2)⁻¹ • ∫y:Plane,H y) := by rw [integral_smul,hs]
    _ = _ := by rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 (inv_ne_zero hη.ne')),one_smul]

theorem centroid {ρ η:ℝ} (hρ:0≤ρ) (hη:0<η) (g:E) (hg:‖g‖≤1/64)
    (hHigh:WienerProjections.low g=0) (hReal:WienerReality.reality g=g) (c:Plane):
    Integrable (fun x:Plane=>TranslatedRadialDensityPath.density η c
      (WienerRadialChart.radius hρ (coordinate hρ g)) x • x) volume ∧
    (∫x:Plane,TranslatedRadialDensityPath.density η c
      (WienerRadialChart.radius hρ (coordinate hρ g)) x • x)=c := by
  let R:=WienerRadialChart.radius hρ (coordinate hρ g)
  have hR:Continuous R:=(WienerAreaChartGeometry.contDiff_one_radius hρ g).continuous
  have hB (θ:ℝ):R θ≤2:=(WienerRadiusGeometry.radius_bounds hρ g hg θ).2
  have hMass:=WienerAreaChartGeometry.unit_mass hρ g hg hHigh hReal
  have hCenter:=WienerAreaChartGeometry.centered hρ g hg hHigh hReal
  have hh:=weighted_affine hη hR hB c (continuous_id:Continuous (fun x:Plane=>x))
  refine ⟨hh.1,?_⟩
  change (∫x:Plane,TranslatedRadialDensityPath.density η c R x • x)=c
  have heq:=hh.2.2
  simp only [id_eq] at heq
  rw [heq]
  have he:(fun y:Plane=>RadialAreaCentroid.density R y • (c+η • y))=
      fun y=>RadialAreaCentroid.density R y • c+η • (RadialAreaCentroid.density R y • y):=by
    funext y
    module
  have hCI:Integrable (fun y:Plane=>RadialAreaCentroid.density R y • c) volume:=hMass.1.smul_const c
  have hηI:Integrable (fun y:Plane=>η • (RadialAreaCentroid.density R y • y)) volume:=by
    simpa only [Pi.smul_apply] using! hCenter.1.smul η
  rw [he,integral_add hCI hηI,integral_smul_const,integral_smul,
    hMass.2,hCenter.2,one_smul,smul_zero,add_zero]


theorem physical_density_first_moment {ρ η τ:ℝ} (hρ:0≤ρ) (hη:0<η) (ε:ℝ)
    (g:ℝ→E) (c:ℝ→Plane) (hg:‖g (τ/η^2)‖≤1/64)
    (hHigh:WienerProjections.low (g (τ/η^2))=0)
    (hReal:WienerReality.reality (g (τ/η^2))=g (τ/η^2)):
    Integrable (fun x:Plane=>WienerPhysicalDensityFlow.density hρ ε η g c τ x • x) volume ∧
      (∫x:Plane,WienerPhysicalDensityFlow.density hρ ε η g c τ x • x)=ε • c (τ/η^2) := by
  have hh:=centroid hρ hη (g (τ/η^2)) hg hHigh hReal (c (τ/η^2))
  have he:(fun x:Plane=>WienerPhysicalDensityFlow.density hρ ε η g c τ x • x)=
      fun x=>ε • (TranslatedRadialDensityPath.density η (c (τ/η^2))
        (WienerRadialChart.radius hρ (coordinate hρ (g (τ/η^2)))) x • x):=by
    funext x
    exact mul_smul _ _ _
  rw [he]
  refine ⟨?_,?_⟩
  · simpa only [Pi.smul_apply] using! hh.1.smul ε
  · rw [integral_smul,hh.2]

end EulerLean.Patch.WienerPhysicalCentroid
