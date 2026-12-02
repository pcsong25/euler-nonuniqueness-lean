import EulerLean.Foundation.PlaneMeasure
import EulerLean.Patch.RadialSelfMomentKernel
import EulerLean.Patch.CorrectedEnergyStatic
import Mathlib.Analysis.Complex.Isometry

/-!
# Actual centered and rotated patch densities

Source: the density mu_rot(y)=mu(b+R_theta y) on PDF pp.78--79. The actual
translation and rotation give a volume-preserving homeomorphic bijection.
Genuine weighted integrability precedes changes of variables. Unit mass
and the ACTUAL centroid prove the zero first moment; radial moments are
the original physical centered moments, including variance and moment24.
No centering, probability, frame dynamics or moment equation is assumed.
-/

noncomputable section
namespace EulerLean.Patch.CenteredRotatingDensity

open Set Filter MeasureTheory Euler CorrectedEnergyStatic RadialSelfMomentKernel
open scoped ENNReal Topology

def coordinates (b : Plane) (θ : ℝ) : Plane ≃ₜ Plane :=
  (rotation (Circle.exp θ)).toHomeomorph.trans (Homeomorph.addLeft b)

@[simp] theorem coordinates_apply (b : Plane) (θ : ℝ) (y : Plane) :
    coordinates b θ y = b + rotation (Circle.exp θ) y := rfl

@[simp] theorem coordinates_symm_apply (b : Plane) (θ : ℝ) (x : Plane) :
    (coordinates b θ).symm x = (rotation (Circle.exp θ)).symm (x - b) := by
  change (rotation (Circle.exp θ)).symm (-b + x) = _
  congr 1
  abel

theorem coordinates_measurePreserving (b : Plane) (θ : ℝ) :
    MeasurePreserving (coordinates b θ) (volume : Measure Plane) volume :=
  (measurePreserving_add_left (volume : Measure Plane) b).comp
    (rotation (Circle.exp θ)).measurePreserving

theorem coordinates_symm_measurePreserving (b : Plane) (θ : ℝ) :
    MeasurePreserving (coordinates b θ).symm (volume : Measure Plane) volume :=
  (coordinates_measurePreserving b θ).symm (coordinates b θ).toMeasurableEquiv

@[simp] theorem norm_coordinates_sub (b : Plane) (θ : ℝ) (y : Plane) :
    ‖coordinates b θ y - b‖ = ‖y‖ := by
  rw [coordinates_apply, add_sub_cancel_left, LinearIsometryEquiv.norm_map]

@[simp] theorem norm_coordinates_symm (b : Plane) (θ : ℝ) (x : Plane) :
    ‖(coordinates b θ).symm x‖ = ‖x - b‖ := by
  rw [coordinates_symm_apply, LinearIsometryEquiv.norm_map]

def density (μ : Plane → ℝ) (b : Plane) (θ : ℝ) (y : Plane) : ℝ := μ (coordinates b θ y)

theorem memLp_density_iff (μ : Plane → ℝ) (b : Plane) (θ : ℝ) (p : ℝ≥0∞) :
    MemLp (density μ b θ) p volume ↔ MemLp μ p volume := by
  have h := (coordinates b θ).toMeasurableEquiv.memLp_map_measure_iff
    (g := μ) (p := p) (μ := (volume : Measure Plane))
  change MemLp μ p (Measure.map (coordinates b θ) volume) ↔ MemLp (density μ b θ) p volume at h
  rw [(coordinates_measurePreserving b θ).map_eq] at h
  exact h.symm

theorem eLpNorm_density (μ : Plane → ℝ) (b : Plane) (θ : ℝ) (p : ℝ≥0∞) :
    eLpNorm (density μ b θ) p volume = eLpNorm μ p volume := by
  calc
    _ = eLpNorm μ p (Measure.map (coordinates b θ) volume) :=
      (coordinates b θ).toMeasurableEquiv.measurableEmbedding.eLpNorm_map_measure.symm
    _ = _ := by rw [(coordinates_measurePreserving b θ).map_eq]

theorem hasCompactSupport_density {μ : Plane → ℝ} (hμ : HasCompactSupport μ) (b : Plane) (θ : ℝ) :
    HasCompactSupport (density μ b θ) := hμ.comp_homeomorph (coordinates b θ)

theorem nonnegative_height {μ : Plane → ℝ} {M : ℝ}
    (hμ : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x ∧ μ x ≤ M) (b : Plane) (θ : ℝ) :
    ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ density μ b θ y ∧ density μ b θ y ≤ M :=
  (coordinates_measurePreserving b θ).quasiMeasurePreserving.ae hμ

theorem integrable_and_integral {μ : Plane → ℝ} (hμ : Integrable μ volume) (b : Plane) (θ : ℝ) :
    Integrable (density μ b θ) volume ∧ (∫ y : Plane, density μ b θ y) = ∫ x : Plane, μ x :=
  ⟨(coordinates_measurePreserving b θ).integrable_comp_of_integrable hμ,
    (coordinates_measurePreserving b θ).integral_comp (coordinates b θ).toMeasurableEquiv.measurableEmbedding μ⟩

/-- Every compact essential support centered at b becomes the actual
same-radius compact essential support about zero, without representative changes. -/
theorem ae_support_closedBall {μ : Plane → ℝ} {b : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b R → μ x = 0) (θ : ℝ) :
    ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → density μ b θ y = 0 := by
  filter_upwards [(coordinates_measurePreserving b θ).quasiMeasurePreserving.ae hs] with y hy
  intro hout
  apply hy
  simpa only [Metric.mem_closedBall, dist_eq_norm, norm_coordinates_sub, sub_zero] using hout

theorem ae_support_ball {μ : Plane → ℝ} {b : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball b R → μ x = 0) (θ : ℝ) :
    ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.ball (0 : Plane) R → density μ b θ y = 0 := by
  filter_upwards [(coordinates_measurePreserving b θ).quasiMeasurePreserving.ae hs] with y hy
  intro hout
  apply hy
  simpa only [Metric.mem_ball, dist_eq_norm, norm_coordinates_sub, sub_zero] using hout

/-- An arbitrary genuine physical weighted integral pulls back to the
same density, with actual integrability established before its equality. -/
theorem weighted_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Plane → ℝ) (b : Plane) (θ : ℝ) (f : Plane → E)
    (hi : Integrable (fun x : Plane => μ x • f ((coordinates b θ).symm x)) volume) :
    Integrable (fun y : Plane => density μ b θ y • f y) volume ∧
      (∫ y : Plane, density μ b θ y • f y) = ∫ x : Plane, μ x • f ((coordinates b θ).symm x) := by
  have heq (y : Plane) : μ (coordinates b θ y) • f ((coordinates b θ).symm (coordinates b θ y)) =
      density μ b θ y • f y := by rw [Homeomorph.symm_apply_apply]; rfl
  refine ⟨((coordinates_measurePreserving b θ).integrable_comp_of_integrable hi).congr
    (Eventually.of_forall heq), ?_⟩
  exact (integral_congr_ae (Eventually.of_forall heq)).symm.trans
    ((coordinates_measurePreserving b θ).integral_comp (coordinates b θ).toMeasurableEquiv.measurableEmbedding
      (fun x : Plane => μ x • f ((coordinates b θ).symm x)))

/-- The same actual unit mass, after genuine L1 change of variables. -/
theorem mass_one {μ : Plane → ℝ} (h1 : MemLp μ 1 volume) (hmass : (∫ x : Plane, μ x) = 1)
    (b : Plane) (θ : ℝ) :
    Integrable (density μ b θ) volume ∧ (∫ y : Plane, density μ b θ y) = 1 := by
  have h := integrable_and_integral (memLp_one_iff_integrable.mp h1) b θ
  exact ⟨h.1, h.2.trans hmass⟩

/-- The actual first moment, with the total mass retained until unit mass
is genuinely supplied. No assigned centroid or zero-moment field is used. -/
theorem first_moment_formula {μ : Plane → ℝ} (hTop : MemLp μ ⊤ volume) {d : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall d R → μ x = 0) (b : Plane) (θ : ℝ) :
    Integrable (fun y : Plane => density μ b θ y • y) volume ∧
      CorrectedEnergyStatic.center (density μ b θ) =
        (rotation (Circle.exp θ)).symm
          (CorrectedEnergyStatic.center μ - (∫ x : Plane, μ x) • b) := by
  let L := (rotation (Circle.exp θ)).symm.toContinuousLinearMap
  have hi : Integrable (fun x : Plane => μ x • (x - b)) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs (continuous_id.sub continuous_const).continuousOn
  have hμ : Integrable μ volume := by
    simpa only [smul_eq_mul, mul_one] using CenteredDensityEstimate.integrable_weighted
      hTop hs (f := fun _ => (1 : ℝ)) continuousOn_const
  have hi0 : Integrable (fun x : Plane => μ x • x) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs continuousOn_id
  have hb := hμ.smul_const b
  have hmean : (∫ x : Plane, μ x • (x - b)) =
      CorrectedEnergyStatic.center μ - (∫ x : Plane, μ x) • b := by
    simp_rw [smul_sub]
    rw [integral_sub hi0 hb, integral_smul_const]
    rfl
  have he (x : Plane) : L (μ x • (x - b)) = μ x • (coordinates b θ).symm x := by
    rw [map_smul, coordinates_symm_apply]
    rfl
  have hphys : Integrable (fun x : Plane => μ x • (coordinates b θ).symm x) volume :=
    (L.integrable_comp hi).congr (Eventually.of_forall he)
  have hrot := weighted_integral μ b θ id hphys
  refine ⟨hrot.1, ?_⟩
  calc
    CorrectedEnergyStatic.center (density μ b θ) =
        ∫ x : Plane, μ x • (coordinates b θ).symm x := hrot.2
    _ = ∫ x : Plane, L (μ x • (x - b)) :=
      integral_congr_ae (Eventually.of_forall fun x => (he x).symm)
    _ = L (∫ x : Plane, μ x • (x - b)) := L.integral_comp_comm hi
    _ = _ := by rw [hmean]; rfl

/-- Centering at the ACTUAL first moment of a unit-mass density proves
the actual zero first moment in rotated coordinates. -/
theorem first_moment_zero {μ : Plane → ℝ} (hTop : MemLp μ ⊤ volume) {d : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall d R → μ x = 0)
    (hmass : (∫ x : Plane, μ x) = 1) (θ : ℝ) :
    Integrable (fun y : Plane => density μ (CorrectedEnergyStatic.center μ) θ y • y) volume ∧
      (∫ y : Plane, density μ (CorrectedEnergyStatic.center μ) θ y • y) = 0 := by
  have h := first_moment_formula hTop hs (CorrectedEnergyStatic.center μ) θ
  simpa only [hmass, one_smul, sub_self, map_zero, CorrectedEnergyStatic.center] using h

/-- ALL actual radial moments in rotated coordinates are the physical
moments about b. Absolute integrability precedes the measure-preserving
change of variables; positivity or probability assumptions are not needed. -/
theorem radialMoment_eq_centered {μ : Plane → ℝ} (hTop : MemLp μ ⊤ volume) {d : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall d R → μ x = 0)
    (b : Plane) (θ : ℝ) (k : ℕ) :
    Integrable (fun y : Plane => density μ b θ y * ‖y‖ ^ k) volume ∧
      radialMoment (density μ b θ) k = ∫ x : Plane, μ x * ‖x - b‖ ^ k := by
  have hi : Integrable (fun x : Plane => μ x • ‖x - b‖ ^ k) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs
      (((continuous_id.sub continuous_const).norm).pow k).continuousOn
  have hphys : Integrable (fun x : Plane => μ x • ‖(coordinates b θ).symm x‖ ^ k) volume := by
    simpa only [norm_coordinates_symm] using hi
  have h := weighted_integral μ b θ (fun y => ‖y‖ ^ k) hphys
  simpa only [smul_eq_mul, norm_coordinates_symm, radialMoment] using h

theorem second_moment_eq_variance {μ : Plane → ℝ} (hTop : MemLp μ ⊤ volume) {d : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall d R → μ x = 0) (θ : ℝ) :
    Integrable (fun y : Plane => density μ (CorrectedEnergyStatic.center μ) θ y * ‖y‖ ^ 2) volume ∧
      radialMoment (density μ (CorrectedEnergyStatic.center μ) θ) 2 = variance μ :=
  radialMoment_eq_centered hTop hs (CorrectedEnergyStatic.center μ) θ 2

theorem twentyFourth_moment_eq_centered {μ : Plane → ℝ} (hTop : MemLp μ ⊤ volume) {d : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall d R → μ x = 0) (θ : ℝ) :
    Integrable (fun y : Plane => density μ (CorrectedEnergyStatic.center μ) θ y * ‖y‖ ^ 24) volume ∧
      radialMoment (density μ (CorrectedEnergyStatic.center μ) θ) 24 =
        ∫ x : Plane, μ x * ‖x - CorrectedEnergyStatic.center μ‖ ^ 24 :=
  radialMoment_eq_centered hTop hs (CorrectedEnergyStatic.center μ) θ 24

end EulerLean.Patch.CenteredRotatingDensity
