import EulerLean.Patch.CenteredStreamRateC1
import EulerLean.Patch.PrescribedExteriorTransport

/-!
# The actual radial rigid-rate expression and its quantitative bound

Source: (7.4), PDF p.77. The finite expression retains both negative
work sums and the positive Omega-prime/2 and Omega/2 terms. Each J_i uses
the genuine fixed-base radial primitive of the ORIGINAL exterior field
at the queried current centroid. Point velocities, the frame defect,
internal errors and exterior variance rates are the original definitions.

Actual V and its spatial Jacobian C1, smooth spatial slices and divergence
zero supply the material-remainder estimate. Genuine current density,
carrier and separation hypotheses give the singular centroid and exterior
variance estimates before the finite algebra is used. The material bound
quantifies INDEPENDENT frozen/receiving indices; its diagonal is used only
after actual spatial matching identifies the source point velocity.

This is a selected-time quantitative bound ONLY. No original energy Q is
changed, and no energy law or identification of this radial rate with Q's
derivative or raw time jets of a merely C0 prescribed stream is asserted.
-/

noncomputable section
namespace EulerLean.Patch.RigidEnergyRateEstimateC1

open Set Filter MeasureTheory Euler
open ClusterCorrectedTransport MaterialStreamHessian
open scoped ENNReal Topology NNReal

/-- The source finite rigid expression with genuine radial J_i. Each
radial base is fixed at the queried slice, and every direction is frozen
in SPACE before its scalar derivative is formed. -/
def radialSourceRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (P : ℝ × Plane → ℝ) (c a : ℝ → Plane) (Ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(∑ i, ε i * CenteredStreamRate.centeredRate (μ i t)
      (ParametricStreamFunction.stream (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (centers μ i t))
      (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) t
      (PointEnergyVelocity.pointVelocity ε (centers μ) P t i)) -
    (∑ i, ε i * inner ℝ (perp (RigidEnergyCorrection.relativeVelocity (fun j => μ j t)
      (PointEnergyVelocity.pointVelocity ε (centers μ) P t) (c t) (a t) (Ω t) i))
      (CentroidDynamics.internalError ε μ i t)) +
    deriv Ω t / 2 * RigidClusterEnergyTransport.signedVariance ε μ t +
    Ω t / 2 * ∑ i, ε i * ClusterVarianceDynamics.exteriorVarianceRate ε μ u i t

/-- Genuine original field/density bounds give the SAME source constant
G times (B+W+|Omega-prime|+|Omega|A) times total variance. -/
theorem source_rate_bound_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (P : ℝ × Plane → ℝ) (c a : ℝ → Plane) (Ω : ℝ → ℝ) (t : ℝ)
    (hε : ∀ i, |ε i| = 1)
    (h1 : ∀ i, MemLp (μ i t) 1 volume) (hTop : ∀ i, MemLp (μ i t) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i t x)
    (hmass : ∀ i, (∫ x : Plane, μ i t x) = 1)
    (hu : AEStronglyMeasurable (u t) volume) {U : ℝ} (hspeed : ∀ x, ‖u t x‖ ≤ U)
    {r ell A B : ℝ} (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 8)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers μ i t) r → μ i t x = 0)
    (hsep : ∀ i j, i ≠ j → ell ≤ ‖centers μ i t - centers μ j t‖)
    (J : ι → Set ℝ) (hJ : ∀ i, IsOpen (J i)) (htJ : ∀ i, t ∈ J i)
    (hV : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
      (J i ×ˢ Metric.ball (centers μ i t) (2 * r)))
    (hG : ∀ i, ContDiffOn ℝ 1
      (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
      (J i ×ˢ Metric.ball (centers μ i t) (2 * r)))
    (hSlice : ∀ i s, s ∈ J i → ContDiffOn ℝ (⊤ : ℕ∞)
      (ClusterVarianceDynamics.exteriorField ε μ u s) (Metric.ball (centers μ i t) (2 * r)))
    (hdiv : ∀ i s, s ∈ J i → ∀ x ∈ Metric.ball (centers μ i t) (2 * r),
      LinearMap.trace ℝ Plane (spatialJacobian
        (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (s, x)).toLinearMap = 0)
    (hstream : ∀ i, perp (gradient (fun x => P (t, x)) (centers μ i t)) =
      ClusterVarianceDynamics.exteriorField ε μ u t (centers μ i t))
    (hDA : ∀ i x, x ∈ Metric.ball (centers μ i t) r →
      ‖fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t) x‖ ≤ A)
    (hDB : ∀ i j x, ‖x - centers μ j t‖ < 2 * r →
      ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (PrescribedExteriorTransport.sourcePointVelocity ε (centers μ)
          (ClusterVarianceDynamics.exteriorField ε μ u) t i) (t, x)‖ ≤ B) :
    |radialSourceRate ε μ u P c a Ω t| ≤
      (1 + 256 * (Fintype.card ι : ℝ) ^ 2 / ell ^ 3) *
        (B + (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ) +
          |deriv Ω t| + |Ω t| * A) * ∑ i, CorrectedEnergyStatic.variance (μ i t) := by
  let V := Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)
  let M := RigidEnergyRateEstimate.defectBound ε μ P c a Ω t
  let I : ι → ℝ := fun i => CorrectedEnergyStatic.variance (μ i t)
  let C := 256 * (Fintype.card ι : ℝ) / ell ^ 3
  have hW := RigidEnergyRateEstimate.norm_relativeVelocity_le_defect ε μ P c a Ω t
  have hpoint := PrescribedExteriorTransport.pointVelocity_eq_source ε (centers μ) P
    (ClusterVarianceDynamics.exteriorField ε μ u) t hstream
  have hI (i : ι) : 0 ≤ I i := integral_nonneg_of_ae
    ((hpos i).mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hIt : 0 ≤ ∑ i, I i := Finset.sum_nonneg fun i _ => hI i
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmat (i : ι) : |CenteredStreamRate.centeredRate (μ i t)
      (ParametricStreamFunction.stream V (centers μ i t)) V t
      (PointEnergyVelocity.pointVelocity ε (centers μ) P t i)| ≤ B * I i := by
    apply (CenteredStreamRateC1.local_stream_rate_bound (hJ i) hr (hTop i) (hpos i) (hmass i)
      (hs i) (hV i) (hG i) (hSlice i) (hdiv i) (htJ i)
      (PointEnergyVelocity.pointVelocity ε (centers μ) P t i) ?_).2.2
    intro x hx
    rw [hpoint]
    exact hDB i i x hx
  have hint (i : ι) : ‖CentroidDynamics.internalError ε μ i t‖ ≤ C * ∑ j, I j := by
    have hb := CentroidAveragingError.internal_centroid_error ε (fun j => μ j t) i hε
      h1 hTop hpos hmass hr hell hrl hs (fun j hj => hsep i j hj.symm)
    have heq : (∫ x : Plane, μ i t x • CentroidAveragingError.internalField ε (fun j => μ j t) i x) -
        CentroidAveragingError.pointField ε (fun j => μ j t) i = CentroidDynamics.internalError ε μ i t := by
      rw [hb.2.1]
      simp only [CentroidDynamics.internalError, ClusterImpulse.internalError,
        CentroidAveragingError.pointField, smul_sub, Finset.sum_sub_distrib]
    rw [heq] at hb
    exact hb.2.2.2
  have hcoarse := CorrectedEnergyStatic.support_common_origin (fun j => μ j t) hs
  have hext (i : ι) : |ClusterVarianceDynamics.exteriorVarianceRate ε μ u i t| ≤ 2 * A * I i := by
    apply ClusterVarianceDynamics.exteriorVarianceRate_bound_of_derivative_at ε μ u i t
      h1 hTop (hmass i) (hpos i) hcoarse hu hspeed hr (hs i) (K := ⟨A, hA⟩)
    · intro x hx
      have hx' := Metric.ball_subset_ball (show r ≤ 2 * r by linarith) hx
      exact ((hSlice i t (htJ i)).contDiffAt (Metric.isOpen_ball.mem_nhds hx')).differentiableAt (by simp)
    · exact hDA i
  have hfinite := RigidEnergyRateEstimate.finite_rate_bound ε
    (fun i => CenteredStreamRate.centeredRate (μ i t)
      (ParametricStreamFunction.stream V (centers μ i t)) V t
      (PointEnergyVelocity.pointVelocity ε (centers μ) P t i))
    I (ClusterVarianceDynamics.exteriorVarianceRate ε μ u · t)
    (RigidEnergyCorrection.relativeVelocity (fun j => μ j t)
      (PointEnergyVelocity.pointVelocity ε (centers μ) P t) (c t) (a t) (Ω t))
    (CentroidDynamics.internalError ε μ · t) (Ω := Ω t) (dΩ := deriv Ω t)
    hε hI M.coe_nonneg hmat hint hW hext
  change |radialSourceRate ε μ u P c a Ω t| ≤
    (B + C * (Fintype.card ι : ℝ) * M + |deriv Ω t| / 2 + |Ω t| * A) * ∑ i, I i at hfinite
  have hextra : 0 ≤ C * (Fintype.card ι : ℝ) * (B + |deriv Ω t| + |Ω t| * A) := by positivity
  have hcoef : B + C * (Fintype.card ι : ℝ) * M + |deriv Ω t| / 2 + |Ω t| * A ≤
      (1 + C * (Fintype.card ι : ℝ)) * (B + M + |deriv Ω t| + |Ω t| * A) := by
    nlinarith [hextra, abs_nonneg (deriv Ω t), M.coe_nonneg]
  refine hfinite.trans ((mul_le_mul_of_nonneg_right hcoef hIt).trans_eq ?_)
  dsimp only [C, I]
  ring

end EulerLean.Patch.RigidEnergyRateEstimateC1
