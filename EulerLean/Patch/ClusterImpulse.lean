import EulerLean.Patch.CentroidAveragingError
import EulerLean.Patch.ClusterEnergy
import EulerLean.Patch.TransportMoment
import EulerLean.Euler.CanonicalJointContinuity

/-!
# Genuine internal cluster impulse identities

Source: page 77, the cancellations preceding (7.4). The errors use the
actual singular pair averages and point fields; the internal variance rates
are actual weighted integrals of the signed cluster's canonical velocity.
All integrabilities precede finite expansion and integral commutation.

The static algebra holds even for general real strengths and signed real
densities, hence applies in particular to nonnegative unit-mass patches
with signs of absolute value one and distinct centroids. No temporal
variance law, centroid ODE, or corrected-energy derivative is assumed.
-/

noncomputable section
namespace EulerLean.Patch.ClusterImpulse

open Set Filter MeasureTheory Euler ClusterEnergy CentroidAveragingError
open scoped ENNReal Topology

def center (μ : Plane → ℝ) : Plane := ∫ x : Plane, μ x • x

def averagedField {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) (i : ι) : Plane :=
  ∫ x : Plane, μ i x • canonicalVelocity (vorticity ε μ) x

def internalError {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) (i : ι) : Plane :=
  (∑ j ∈ Finset.univ.erase i, ε j • pairAverage (μ i) (μ j)) - pointField ε μ i

def internalVarianceRate {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) (i : ι) : ℝ :=
  2 * ∫ x : Plane, μ i x * inner ℝ (x - center (μ i)) (canonicalVelocity (vorticity ε μ) x)

theorem sum_antisymmetric {ι F : Type*} [Fintype ι] [Ring F] [NoZeroDivisors F] [CharZero F]
    (f : ι → ι → F) (hf : ∀ i j, f j i = -f i j) : (∑ i, ∑ j, f i j) = 0 := by
  apply CharZero.eq_neg_self_iff.mp
  calc
    _ = ∑ j, ∑ i, f i j := Finset.sum_comm
    _ = ∑ i, ∑ j, -f i j := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hf i j
    _ = _ := by simp only [Finset.sum_neg_distrib]

/-- Actual L1/top kernel rows justify finite linearity at EVERY point. -/
theorem canonical_vorticity {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ)
    (h1 : ∀ i, MemLp (μ i) 1 volume) (hT : ∀ i, MemLp (μ i) ⊤ volume) (x : Plane) :
    canonicalVelocity (vorticity ε μ) x = ∑ i, ε i • canonicalVelocity (μ i) x := by
  have hi (i : ι) : Integrable (fun y : Plane => ε i • (μ i y • kernel (x - y))) volume :=
    (integrable_vorticity_smul_kernel_of_memLp_one_top (h1 i) (hT i) x).smul (ε i)
  have heq : (fun y : Plane => vorticity ε μ y • kernel (x - y)) =
      fun y => ∑ i, ε i • (μ i y • kernel (x - y)) := by
    funext y
    simp only [vorticity, Finset.sum_smul, smul_smul]
  unfold canonicalVelocity
  rw [heq, integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_smul]

/-- Both singular product integrability and each actual averaged velocity
are derived before the cluster's finite sum is integrated. -/
theorem averagedField_eq_pair_sum {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ)
    (h1 : ∀ i, MemLp (μ i) 1 volume) (hT : ∀ i, MemLp (μ i) ⊤ volume) (i : ι) :
    Integrable (fun x : Plane => μ i x • canonicalVelocity (vorticity ε μ) x) volume ∧
      averagedField ε μ i = ∑ j, ε j • pairAverage (μ i) (μ j) := by
  have hp (j : ι) := pairAverage_fubini (h1 i) (hT i) (h1 j)
  have hi (j : ι) : Integrable (fun x : Plane => ε j • (μ i x • canonicalVelocity (μ j) x)) volume :=
    (hp j).2.1.smul (ε j)
  have heq : (fun x : Plane => μ i x • canonicalVelocity (vorticity ε μ) x) =
      fun x => ∑ j, ε j • (μ i x • canonicalVelocity (μ j) x) := by
    funext x
    rw [canonical_vorticity ε μ h1 hT, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact integrable_finsetSum _ fun j _ => hi j
  · unfold averagedField
    rw [heq, integral_finsetSum _ (fun j _ => hi j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_smul, (hp j).2.2.2.1]

/-- The actual self centroid average vanishes, so the source error is
exactly the averaged full internal field minus the point field. -/
theorem internalError_eq_average_sub_point {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ)
    (h1 : ∀ i, MemLp (μ i) 1 volume) (hT : ∀ i, MemLp (μ i) ⊤ volume) (i : ι) :
    internalError ε μ i = averagedField ε μ i - pointField ε μ i := by
  have hz : pairAverage (μ i) (μ i) = 0 := KernelMoment.integral_self_interactionDensity_eq_zero (h1 i) (hT i)
  have he := Finset.sum_erase_add Finset.univ (fun j => ε j • pairAverage (μ i) (μ j)) (Finset.mem_univ i)
  rw [hz, smul_zero, add_zero] at he
  rw [internalError, he, (averagedField_eq_pair_sum ε μ h1 hT i).2]

/-- The omitted diagonal term of the point field is the actual zero kernel. -/
theorem pointField_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) (i : ι) :
    pointField ε μ i = ∑ j, ε j • kernel (center (μ i) - center (μ j)) := by
  have he := Finset.sum_erase_add Finset.univ
    (fun j => ε j • kernel (center (μ i) - center (μ j))) (Finset.mem_univ i)
  simpa only [sub_self, kernel_zero, smul_zero, add_zero, pointField, center] using he

theorem point_linear_impulse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) : (∑ i, ε i • pointField ε μ i) = 0 := by
  simp_rw [pointField_eq_sum, Finset.smul_sum, smul_smul]
  apply sum_antisymmetric
  intro i j
  rw [show center (μ j) - center (μ i) = -(center (μ i) - center (μ j)) by abel, kernel_neg, smul_neg]
  rw [mul_comm]

theorem point_angular_impulse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) :
    (∑ i, ε i * inner ℝ (center (μ i)) (pointField ε μ i)) = 0 := by
  simp_rw [pointField_eq_sum, inner_sum, real_inner_smul_right, Finset.mul_sum]
  apply sum_antisymmetric
  intro i j
  have hp := Vortex.inner_self_kernel (center (μ i) - center (μ j))
  rw [inner_sub_left] at hp
  rw [show center (μ j) - center (μ i) = -(center (μ i) - center (μ j)) by abel,
    kernel_neg, inner_neg_right]
  rw [sub_eq_zero.mp hp]
  ring

/-- The first source impulse identity, from actual singular self cancellation
and the proved point-kernel impulse, rather than an impulse hypothesis. -/
theorem linear_impulse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ)
    (h1 : ∀ i, MemLp (μ i) 1 volume) (hT : ∀ i, MemLp (μ i) ⊤ volume) :
    (∑ i, ε i • internalError ε μ i) = 0 := by
  have hi (i : ι) := (averagedField_eq_pair_sum ε μ h1 hT i).1
  have heq : (fun x : Plane => vorticity ε μ x • canonicalVelocity (vorticity ε μ) x) =
      fun x => ∑ i, ε i • (μ i x • canonicalVelocity (vorticity ε μ) x) := by
    funext x
    simp only [vorticity, Finset.sum_smul, smul_smul]
  have hsum : (∑ i, ε i • averagedField ε μ i) = 0 := by
    have hz := (KernelMoment.canonical_self_centroid_cancellation
      (memLp_vorticity ε μ h1) (memLp_vorticity ε μ hT)).2
    have his (i : ι) : Integrable
        (fun x : Plane => ε i • (μ i x • canonicalVelocity (vorticity ε μ) x)) volume :=
      (hi i).smul (ε i)
    rw [heq, integral_finsetSum _ (fun i _ => his i)] at hz
    simpa only [averagedField, integral_smul] using hz
  simp_rw [internalError_eq_average_sub_point ε μ h1 hT, smul_sub]
  rw [Finset.sum_sub_distrib, hsum, point_linear_impulse, sub_self]

/-- Actual continuity of the canonical signed sum and essential compact
support make every weighted linear moment genuinely integrable. -/
theorem integrable_cluster_moment {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ)
    (h1 : ∀ i, MemLp (μ i) 1 volume) (hT : ∀ i, MemLp (μ i) ⊤ volume) {R : ℝ}
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ i x = 0)
    (i : ι) (b : Plane) :
    Integrable (fun x : Plane => μ i x * inner ℝ (x - b) (canonicalVelocity (vorticity ε μ) x)) volume := by
  have hv := continuous_canonicalVelocity_of_memLp_one_top (memLp_vorticity ε μ h1) (memLp_vorticity ε μ hT)
  exact CenteredDensityEstimate.integrable_weighted (hT i) (hs i)
    (((continuous_id.sub continuous_const).inner hv).continuousOn)

/-- The actual centered internal rate is expanded only after both scalar
moments and the actual averaged vector field are integrable. -/
theorem internalVarianceRate_eq {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ)
    (h1 : ∀ i, MemLp (μ i) 1 volume) (hT : ∀ i, MemLp (μ i) ⊤ volume) {R : ℝ}
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ i x = 0)
    (i : ι) :
    internalVarianceRate ε μ i = 2 *
      ((∫ x : Plane, μ i x * inner ℝ x (canonicalVelocity (vorticity ε μ) x)) -
        inner ℝ (center (μ i)) (averagedField ε μ i)) := by
  have hi : Integrable (fun x : Plane => μ i x * inner ℝ x (canonicalVelocity (vorticity ε μ) x)) volume := by
    simpa only [sub_zero] using integrable_cluster_moment ε μ h1 hT hs i 0
  have hv := (averagedField_eq_pair_sum ε μ h1 hT i).1
  have hc : Integrable (fun x : Plane => μ i x *
      inner ℝ (center (μ i)) (canonicalVelocity (vorticity ε μ) x)) volume := by
    simpa only [map_smul, smul_eq_mul, innerSL_apply_apply] using (innerSL ℝ (center (μ i))).integrable_comp hv
  have hci : (∫ x : Plane, μ i x * inner ℝ (center (μ i))
      (canonicalVelocity (vorticity ε μ) x)) = inner ℝ (center (μ i)) (averagedField ε μ i) := by
    simpa only [map_smul, smul_eq_mul, averagedField, innerSL_apply_apply] using
      (innerSL ℝ (center (μ i))).integral_comp_comm hv
  have heq : (fun x : Plane => μ i x * inner ℝ (x - center (μ i))
      (canonicalVelocity (vorticity ε μ) x)) = fun x =>
      μ i x * inner ℝ x (canonicalVelocity (vorticity ε μ) x) -
        μ i x * inner ℝ (center (μ i)) (canonicalVelocity (vorticity ε μ) x) := by
    funext x
    rw [inner_sub_left]
    ring
  rw [internalVarianceRate, heq, integral_sub hi hc, hci]

/-- The actual total angular self-interaction is zero. Essential support
is sufficient: the existing proved compact-representative bridge is used,
without adding a pointwise support assumption to any density. -/
theorem angular_average_sum_eq_zero {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ)
    (h1 : ∀ i, MemLp (μ i) 1 volume) (hT : ∀ i, MemLp (μ i) ⊤ volume) {R : ℝ}
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ i x = 0) :
    (∑ i, ε i * ∫ x : Plane, μ i x * inner ℝ x (canonicalVelocity (vorticity ε μ) x)) = 0 := by
  have hws : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (0 : Plane) (R + 1) →
      vorticity ε μ x = 0 := by
    filter_upwards [support_vorticity ε μ hs] with x hx
    exact fun hn => hx (fun hc => hn ((Metric.closedBall_subset_ball (by linarith : R < R + 1)) hc))
  have hz := (TransportMoment.canonical_quadratic_cancellation_of_ae_support
    (memLp_vorticity ε μ h1) (memLp_vorticity ε μ hT) hws (0 : Plane)).2
  simp only [sub_zero] at hz
  have hi (i : ι) : Integrable (fun x : Plane => ε i *
      (μ i x * inner ℝ x (canonicalVelocity (vorticity ε μ) x))) volume := by
    have him : Integrable (fun x : Plane => μ i x * inner ℝ x
        (canonicalVelocity (vorticity ε μ) x)) volume := by
      simpa only [sub_zero] using integrable_cluster_moment ε μ h1 hT hs i 0
    exact him.const_mul _
  have heq : (fun x : Plane => vorticity ε μ x * inner ℝ x (canonicalVelocity (vorticity ε μ) x)) =
      fun x => ∑ i, ε i * (μ i x * inner ℝ x (canonicalVelocity (vorticity ε μ) x)) := by
    funext x
    simp only [vorticity, Finset.sum_mul, mul_assoc]
  rw [heq, integral_finsetSum _ (fun i _ => hi i)] at hz
  simpa only [integral_const_mul] using hz

/-- Exact second source impulse identity, with the actual internal variance
rate and all its spatial integrabilities proved. Its sign yields the
positive `(Omega/2) * sum epsilon_i I_i` rotation correction on page 77. -/
theorem angular_impulse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ)
    (h1 : ∀ i, MemLp (μ i) 1 volume) (hT : ∀ i, MemLp (μ i) ⊤ volume) {R : ℝ}
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ i x = 0) :
    (∀ i, Integrable (fun x : Plane => μ i x * inner ℝ (x - center (μ i))
      (canonicalVelocity (vorticity ε μ) x)) volume) ∧
      (∑ i, ε i * inner ℝ (center (μ i)) (internalError ε μ i)) =
        -(1 / 2 : ℝ) * ∑ i, ε i * internalVarianceRate ε μ i := by
  have hdelta : (∑ i, ε i * inner ℝ (center (μ i)) (internalError ε μ i)) =
      ∑ i, ε i * inner ℝ (center (μ i)) (averagedField ε μ i) := by
    simp_rw [internalError_eq_average_sub_point ε μ h1 hT, inner_sub_right, mul_sub]
    rw [Finset.sum_sub_distrib, point_angular_impulse, sub_zero]
  have hsum : (∑ i, ε i * internalVarianceRate ε μ i) =
      -2 * ∑ i, ε i * inner ℝ (center (μ i)) (averagedField ε μ i) := by
    simp_rw [internalVarianceRate_eq ε μ h1 hT hs]
    have heq (i : ι) : ε i * (2 *
        ((∫ x : Plane, μ i x * inner ℝ x (canonicalVelocity (vorticity ε μ) x)) -
          inner ℝ (center (μ i)) (averagedField ε μ i))) =
        2 * (ε i * (∫ x : Plane, μ i x * inner ℝ x (canonicalVelocity (vorticity ε μ) x))) -
          2 * (ε i * inner ℝ (center (μ i)) (averagedField ε μ i)) := by ring
    simp_rw [heq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [angular_average_sum_eq_zero ε μ h1 hT hs]
    ring
  refine ⟨fun i => integrable_cluster_moment ε μ h1 hT hs i _, ?_⟩
  rw [hdelta, hsum]
  ring

end EulerLean.Patch.ClusterImpulse
