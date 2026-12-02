import EulerLean.Patch.ClusterSourceEnergyRate
import EulerLean.Patch.CorrectedEnergyAbsorption
import EulerLean.Patch.RigidClusterEnergyTransport

/-!
# Quantitative rigid-frame energy-rate estimates

Source: page77 after (7.4). The finite norm estimate retains the product
|Omega| A and the derivative |Omega'|. It never introduces |Omega| alone.
The source-facing specialization must derive the component estimates
from actual local fields and actual singular centroid errors.
-/

noncomputable section
namespace EulerLean.Patch.RigidEnergyRateEstimate

open Set Filter MeasureTheory Euler
open scoped ENNReal Topology NNReal

def defectBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (P : ℝ × Plane → ℝ)
    (c a : ℝ → Plane) (Ω : ℝ → ℝ) (t : ℝ) : ℝ≥0 :=
  Finset.univ.sup fun i => ‖RigidEnergyCorrection.relativeVelocity (fun j => μ j t)
    (PointEnergyVelocity.pointVelocity ε (ClusterCorrectedTransport.centers μ) P t)
    (c t) (a t) (Ω t) i‖₊

theorem norm_relativeVelocity_le_defect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (P : ℝ × Plane → ℝ)
    (c a : ℝ → Plane) (Ω : ℝ → ℝ) (t : ℝ) (i : ι) :
    ‖RigidEnergyCorrection.relativeVelocity (fun j => μ j t)
      (PointEnergyVelocity.pointVelocity ε (ClusterCorrectedTransport.centers μ) P t)
      (c t) (a t) (Ω t) i‖ ≤ (defectBound ε μ P c a Ω t : ℝ) := by
  exact_mod_cast (Finset.le_sup (f := fun i =>
    ‖RigidEnergyCorrection.relativeVelocity (fun j => μ j t)
      (PointEnergyVelocity.pointVelocity ε (ClusterCorrectedTransport.centers μ) P t)
      (c t) (a t) (Ω t) i‖₊) (Finset.mem_univ i))

theorem abs_signed_sum_le {ι : Type*} [Fintype ι]
    (ε f I : ι → ℝ) (hε : ∀ i, |ε i| = 1) {C : ℝ}
    (hf : ∀ i, |f i| ≤ C * I i) : |∑ i, ε i * f i| ≤ C * ∑ i, I i := by
  calc
    _ ≤ ∑ i, |ε i * f i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |f i| := by simp only [abs_mul, hε, one_mul]
    _ ≤ ∑ i, C * I i := Finset.sum_le_sum fun i _ => hf i
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Finite algebra for the exact four source terms. These component
bounds are discharged by actual field calculus in the specialization. -/
theorem finite_rate_bound {ι : Type*} [Fintype ι]
    (ε J I E : ι → ℝ) (W δ : ι → Plane) {Ω dΩ B A C M : ℝ}
    (hε : ∀ i, |ε i| = 1) (hI : ∀ i, 0 ≤ I i)
    (hM : 0 ≤ M)
    (hJ : ∀ i, |J i| ≤ B * I i)
    (hδ : ∀ i, ‖δ i‖ ≤ C * ∑ j, I j)
    (hW : ∀ i, ‖W i‖ ≤ M)
    (hE : ∀ i, |E i| ≤ 2 * A * I i) :
    |-(∑ i, ε i * J i) - (∑ i, ε i * inner ℝ (perp (W i)) (δ i)) +
        dΩ / 2 * (∑ i, ε i * I i) + Ω / 2 * (∑ i, ε i * E i)| ≤
      (B + C * (Fintype.card ι : ℝ) * M + |dΩ| / 2 + |Ω| * A) * ∑ i, I i := by
  have hj := abs_signed_sum_le ε J I hε hJ
  have he := abs_signed_sum_le ε E I hε hE
  have hi := abs_signed_sum_le ε I I hε (fun i => by rw [abs_of_nonneg (hI i), one_mul])
  have hw : |∑ i, ε i * inner ℝ (perp (W i)) (δ i)| ≤
      (Fintype.card ι : ℝ) * (M * (C * ∑ j, I j)) := by
    calc
      _ ≤ ∑ i, |ε i * inner ℝ (perp (W i)) (δ i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, M * (C * ∑ j, I j) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, hε, one_mul, ← Real.norm_eq_abs]
        apply (norm_inner_le_norm _ _).trans
        rw [norm_perp]
        exact mul_le_mul (hW i) (hδ i) (norm_nonneg _) hM
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hrot := mul_le_mul_of_nonneg_left hi
    (div_nonneg (abs_nonneg dΩ) (by norm_num : (0 : ℝ) ≤ 2))
  have hext := mul_le_mul_of_nonneg_left he
    (div_nonneg (abs_nonneg Ω) (by norm_num : (0 : ℝ) ≤ 2))
  have htri := (abs_add_le
    (-(∑ i, ε i * J i) - (∑ i, ε i * inner ℝ (perp (W i)) (δ i)) +
      dΩ / 2 * (∑ i, ε i * I i)) (Ω / 2 * (∑ i, ε i * E i))).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  have hsub : |-(∑ i, ε i * J i) - (∑ i, ε i * inner ℝ (perp (W i)) (δ i))| ≤
      |∑ i, ε i * J i| + |∑ i, ε i * inner ℝ (perp (W i)) (δ i)| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (-(∑ i, ε i * J i))
      (-(∑ i, ε i * inner ℝ (perp (W i)) (δ i)))
  simp only [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  nlinarith [htri, hsub, hj, hw, hrot, hext]

/-- Source-facing pointwise estimate for the ACTUAL rate in (7.4).
Every component estimate is derived here from the real material Jacobian,
real exterior spatial derivative and singular centroid averaging bounds.
The supplied local products describe the stopped support neighborhood. -/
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
      x ∉ Metric.ball (CorrectedEnergyStatic.center (μ i t)) r → μ i t x = 0)
    (hsep : ∀ i j, i ≠ j →
      ell ≤ ‖CorrectedEnergyStatic.center (μ i t) - CorrectedEnergyStatic.center (μ j t)‖)
    (J : ι → Set ℝ) (hJ : ∀ i, IsOpen (J i)) (htJ : ∀ i, t ∈ J i)
    (hV : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
      (J i ×ˢ Metric.ball (CorrectedEnergyStatic.center (μ i t)) (2 * r)))
    (hdiv : ∀ i s, s ∈ J i → ∀ x ∈ Metric.ball (CorrectedEnergyStatic.center (μ i t)) (2 * r),
      LinearMap.trace ℝ Plane
        (MaterialStreamHessian.spatialJacobian
          (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (s, x)).toLinearMap = 0)
    (hP : ∀ i s, s ∈ J i → ∀ x ∈ Metric.ball (CorrectedEnergyStatic.center (μ i t)) (2 * r),
      ContDiffAt ℝ 3 P (s, x))
    (hstream : ∀ i s, s ∈ J i → ∀ x ∈ Metric.ball (CorrectedEnergyStatic.center (μ i t)) (2 * r),
      perp (gradient (fun y : Plane => P (s, y)) x) = ClusterVarianceDynamics.exteriorField ε μ u s x)
    (hDA : ∀ i x, x ∈ Metric.ball (CorrectedEnergyStatic.center (μ i t)) r →
      ‖fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t) x‖ ≤ A)
    (hDB : ∀ i x, ‖x - CorrectedEnergyStatic.center (μ i t)‖ < 2 * r →
      ‖MaterialStreamHessian.materialJacobian
        (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (PointEnergyVelocity.pointVelocity ε (ClusterCorrectedTransport.centers μ) P t i) (t, x)‖ ≤ B) :
    |RigidClusterEnergyTransport.sourceRate ε μ u P c a Ω t| ≤
      (1 + 256 * (Fintype.card ι : ℝ) ^ 2 / ell ^ 3) *
        (B + (defectBound ε μ P c a Ω t : ℝ) + |deriv Ω t| + |Ω t| * A) *
          ∑ i, CorrectedEnergyStatic.variance (μ i t) := by
  let M := defectBound ε μ P c a Ω t
  have hW := norm_relativeVelocity_le_defect ε μ P c a Ω t
  let I : ι → ℝ := fun i => CorrectedEnergyStatic.variance (μ i t)
  let C := 256 * (Fintype.card ι : ℝ) / ell ^ 3
  have hI (i : ι) : 0 ≤ I i := integral_nonneg_of_ae
    ((hpos i).mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hIt : 0 ≤ ∑ i, I i := Finset.sum_nonneg fun i _ => hI i
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmat (i : ι) : |CenteredStreamRate.centeredRate (μ i t) P
      (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) t
      (PointEnergyVelocity.pointVelocity ε (ClusterCorrectedTransport.centers μ) P t i)| ≤ B * I i :=
    (CenteredStreamRate.local_scalar_rate_bound (hJ i) hr (hTop i) (hpos i) (hmass i)
      (hs i) (hV i) (hdiv i) (hP i) (hstream i) (htJ i) _ (hDB i)).2.2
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
    have hslice : ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t)
        (Metric.ball (CorrectedEnergyStatic.center (μ i t)) (2 * r)) :=
      (hV i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨htJ i, hx⟩)
    apply ClusterVarianceDynamics.exteriorVarianceRate_bound_of_derivative_at ε μ u i t
      h1 hTop (hmass i) (hpos i) hcoarse hu hspeed hr (hs i) (K := ⟨A, hA⟩)
    · intro x hx
      have hx' := Metric.ball_subset_ball (show r ≤ 2 * r by linarith) hx
      exact (hslice.contDiffAt (Metric.isOpen_ball.mem_nhds hx')).differentiableAt (by simp)
    · exact hDA i
  have hfinite := finite_rate_bound ε
    (fun i => CenteredStreamRate.centeredRate (μ i t) P
      (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) t
      (PointEnergyVelocity.pointVelocity ε (ClusterCorrectedTransport.centers μ) P t i))
    I (ClusterVarianceDynamics.exteriorVarianceRate ε μ u · t)
    (RigidEnergyCorrection.relativeVelocity (fun j => μ j t)
      (PointEnergyVelocity.pointVelocity ε (ClusterCorrectedTransport.centers μ) P t) (c t) (a t) (Ω t))
    (CentroidDynamics.internalError ε μ · t) (Ω := Ω t) (dΩ := deriv Ω t)
    hε hI M.coe_nonneg hmat hint hW hext
  change |RigidClusterEnergyTransport.sourceRate ε μ u P c a Ω t| ≤
    (B + C * (Fintype.card ι : ℝ) * M + |deriv Ω t| / 2 + |Ω t| * A) * ∑ i, I i at hfinite
  have hextra : 0 ≤ C * (Fintype.card ι : ℝ) * (B + |deriv Ω t| + |Ω t| * A) := by positivity
  have hcoef : B + C * (Fintype.card ι : ℝ) * M + |deriv Ω t| / 2 + |Ω t| * A ≤
      (1 + C * (Fintype.card ι : ℝ)) * (B + M + |deriv Ω t| + |Ω t| * A) := by
    nlinarith [hextra, abs_nonneg (deriv Ω t), M.coe_nonneg]
  have hc := mul_le_mul_of_nonneg_right hcoef hIt
  refine hfinite.trans (hc.trans_eq ?_)
  dsimp only [C, I]
  ring

end EulerLean.Patch.RigidEnergyRateEstimate
