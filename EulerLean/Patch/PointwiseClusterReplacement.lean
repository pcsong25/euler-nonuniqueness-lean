import EulerLean.Patch.CentroidDynamics

/-!
# Actual pointwise replacement of the other patches by their centroids

Source: PDF page 78, the regular remainder preceding the self-interaction.
The receiving point is arbitrary in the provided support ball. Actual
kernel row integrability and the genuine vector centroid Taylor estimate
precede finite field algebra. No replacement error or centroid ODE is
assumed. The last theorem uses the actual common flow to derive the
centroid derivative, while the exterior field is defined as u-K*omega.
The coordinates here are physical and untranslated; rotating covariance
and concentration are separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.PointwiseClusterReplacement

open Set Filter MeasureTheory Euler CentroidAveragingError TransportMoment
open scoped ENNReal Topology

def pointRegularField {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) (i : ι) (x : Plane) : Plane :=
  ∑ j ∈ Finset.univ.erase i, ε j • kernel (x - (∫ y : Plane, μ j y • y))

def replacementError {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) (i : ι) (x : Plane) : Plane :=
  internalField ε μ i x - pointRegularField ε μ i x

/-- The original canonical row is genuinely integrable before oddness
converts the existing vector Taylor estimate to the physical orientation. -/
theorem canonical_centroid_error {μ : Plane → ℝ} {x : Plane} {r ell : ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ y) (hmass : (∫ y : Plane, μ y) = 1)
    (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 4)
    (hs : ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.ball (∫ z : Plane, μ z • z) r → μ y = 0)
    (hsep : ell ≤ ‖(∫ z : Plane, μ z • z) - x‖) :
    Integrable (fun y : Plane => μ y • kernel (x - y)) volume ∧
      ‖canonicalVelocity μ x - kernel (x - (∫ y : Plane, μ y • y))‖ ≤
        (16 / ell ^ 3) * ∫ y : Plane, μ y * ‖y - (∫ z : Plane, μ z • z)‖ ^ 2 := by
  have hi := integrable_vorticity_smul_kernel_of_memLp_one_top h1 hTop x
  have hmean := kernel_centroid_error hTop hpos hmass hr hell hrl hs hsep
  have hrev (y : Plane) : kernel (x - y) = -kernel (y - x) := by
    rw [show x - y = -(y - x) by abel, kernel_neg]
  have heq : canonicalVelocity μ x - kernel (x - (∫ y : Plane, μ y • y)) =
      -((∫ y : Plane, μ y • kernel (y - x)) - kernel ((∫ y : Plane, μ y • y) - x)) := by
    unfold canonicalVelocity
    simp_rw [hrev, smul_neg, integral_neg]
    abel
  refine ⟨hi, ?_⟩
  rw [heq, norm_neg]
  exact hmean.2

/-- At EVERY point of the receiving ball the actual other-patch field
differs from the true centroid point field by a cubic-separation multiple
of the other actual variances. No pointwise density representative is used. -/
theorem replacement_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) (i : ι) (hε : ∀ j, |ε j| = 1)
    (h1 : ∀ j, MemLp (μ j) 1 volume) (hTop : ∀ j, MemLp (μ j) ⊤ volume)
    (hpos : ∀ j, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ j y)
    (hmass : ∀ j, (∫ y : Plane, μ j y) = 1) {r ell : ℝ}
    (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16)
    (hs : ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.ball (∫ z : Plane, μ j z • z) r → μ j y = 0)
    (hsep : ∀ j, j ≠ i → ell ≤ ‖(∫ y : Plane, μ i y • y) - (∫ y : Plane, μ j y • y)‖)
    {x : Plane} (hx : ‖x - (∫ y : Plane, μ i y • y)‖ < r) :
    (∀ j, Integrable (fun y : Plane => μ j y • kernel (x - y)) volume) ∧
      ‖replacementError ε μ i x‖ ≤
        (128 / ell ^ 3) * ∑ j, ∫ y : Plane, μ j y * ‖y - (∫ z : Plane, μ j z • z)‖ ^ 2 := by
  let I : ι → ℝ := fun j => ∫ y : Plane, μ j y * ‖y - (∫ z : Plane, μ j z • z)‖ ^ 2
  have hI (j : ι) : 0 ≤ I j := integral_nonneg_of_ae (hpos j |>.mono fun y hy => mul_nonneg hy (sq_nonneg _))
  have hrow (j : ι) := integrable_vorticity_smul_kernel_of_memLp_one_top (h1 j) (hTop j) x
  have hj (j : ι) (hji : j ≠ i) :
      ‖canonicalVelocity (μ j) x - kernel (x - (∫ y : Plane, μ j y • y))‖ ≤ (128 / ell ^ 3) * I j := by
    have htri : ‖(∫ y : Plane, μ i y • y) - (∫ y : Plane, μ j y • y)‖ ≤
        ‖x - (∫ y : Plane, μ i y • y)‖ + ‖(∫ y : Plane, μ j y • y) - x‖ := by
      simpa only [sub_add_sub_cancel, norm_sub_rev] using
        norm_add_le ((∫ y : Plane, μ i y • y) - x) (x - (∫ y : Plane, μ j y • y))
    have hsepX : ell / 2 ≤ ‖(∫ y : Plane, μ j y • y) - x‖ := by linarith [hsep j hji]
    have hm := canonical_centroid_error (h1 j) (hTop j) (hpos j) (hmass j) hr (half_pos hell)
      (show r ≤ (ell / 2) / 4 by linarith) (hs j) hsepX
    have he : 16 / (ell / 2) ^ 3 = 128 / ell ^ 3 := by field_simp; ring
    simpa only [he] using hm.2
  refine ⟨hrow, ?_⟩
  have heq : replacementError ε μ i x = ∑ j ∈ Finset.univ.erase i,
      ε j • (canonicalVelocity (μ j) x - kernel (x - (∫ y : Plane, μ j y • y))) := by
    simp only [replacementError, internalField, pointRegularField, smul_sub, Finset.sum_sub_distrib]
  rw [heq]
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, ‖ε j • (canonicalVelocity (μ j) x - kernel (x - (∫ y : Plane, μ j y • y)))‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.univ.erase i, (128 / ell ^ 3) * I j := by
      apply Finset.sum_le_sum
      intro j hjmem
      rw [norm_smul, Real.norm_eq_abs, hε j, one_mul]
      exact hj j (Finset.mem_erase.mp hjmem).1
    _ = (128 / ell ^ 3) * ∑ j ∈ Finset.univ.erase i, I j := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset (s := Finset.univ) (a := i))
        (fun j _ _ => hI j)) (by positivity)

/-- The actual exterior velocity, not a freely supplied decomposition. -/
def exteriorVelocity {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) (x : Plane) : Plane :=
  u t x - canonicalVelocity (ClusterEnergy.vorticity ε (fun j => μ j t)) x

/-- The source frozen field in physical, nonrotating coordinates. -/
def flatFrozenField {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (i : ι) (t : ℝ) (x : Plane) : Plane :=
  ε i • kernel (x - centroid (μ i) t) +
    (pointRegularField ε (fun j => μ j t) i x - pointField ε (fun j => μ j t) i) +
      (exteriorVelocity ε μ u t x - exteriorVelocity ε μ u t (centroid (μ i) t))

/-- Literal difference remaining after the true self correction and
the frozen field have been subtracted from the actual centered velocity. -/
def centeredRemainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (i : ι) (t : ℝ) (x : Plane) : Plane :=
  u t x - deriv (centroid (μ i)) t - flatFrozenField ε μ u i t x -
    ε i • (canonicalVelocity (μ i t) x - kernel (x - centroid (μ i) t))

/-- Genuine row integrability gives finite canonical linearity before
the exact source-rate algebra. Both centroid errors remain literal. -/
theorem source_remainder_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (i : ι) (t : ℝ)
    (h1 : ∀ j, MemLp (μ j t) 1 volume) (hTop : ∀ j, MemLp (μ j t) ⊤ volume) (x : Plane) :
    u t x - CentroidDynamics.sourceRate ε μ (exteriorVelocity ε μ u) i t - flatFrozenField ε μ u i t x -
      ε i • (canonicalVelocity (μ i t) x - kernel (x - centroid (μ i) t)) =
      replacementError ε (fun j => μ j t) i x - CentroidDynamics.internalError ε μ i t -
        CentroidDynamics.exteriorError (μ i) (exteriorVelocity ε μ u) t := by
  have hcanonical : canonicalVelocity (ClusterEnergy.vorticity ε (fun j => μ j t)) x =
      ε i • canonicalVelocity (μ i t) x + internalField ε (fun j => μ j t) i x := by
    rw [ClusterImpulse.canonical_vorticity ε (fun j => μ j t) h1 hTop]
    have he := Finset.sum_erase_add Finset.univ
      (fun j => ε j • canonicalVelocity (μ j t) x) (Finset.mem_univ i)
    exact he.symm.trans (add_comm _ _)
  have hfield : u t x = ε i • canonicalVelocity (μ i t) x + internalField ε (fun j => μ j t) i x +
      exteriorVelocity ε μ u t x := by
    dsimp only [exteriorVelocity]
    rw [hcanonical]
    abel
  rw [hfield]
  simp only [CentroidDynamics.sourceRate, CentroidDynamics.pointVelocity, flatFrozenField,
    replacementError, smul_sub]
  abel

/-- The actual SAME transported family supplies the centroid derivative
at almost every physical time. Actual patch properties and both centroid
error estimates are derived before proving the pointwise remainder bound.
The supplied support/separation neighborhoods describe the stopped time
interval; no future support or variance bound is assumed or concluded. -/
theorem centered_remainder_bound_ae {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (htransport : ∀ j, Flow.ExactTransport (μ j) (μ₀ j) X)
    (h1 : ∀ j, MemLp (μ₀ j) 1 volume) (hTop : ∀ j, MemLp (μ₀ j) ⊤ volume)
    (hpos : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ j x)
    (hmass : ∀ j, (∫ x : Plane, μ₀ j x) = 1) (hc : ∀ j, HasCompactSupport (μ₀ j))
    (hμ : ∀ j, AEStronglyMeasurable (Function.uncurry (μ j)) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u t x‖ ≤ U)
    (hε : ∀ j, |ε j| = 1) (i : ι) {r ell : ℝ} (H : ℝ → ℝ)
    (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centroid (μ j) t) r → μ j t x = 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, j ≠ i → ell ≤ ‖centroid (μ i) t - centroid (μ j) t‖)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖x - centroid (μ i) t‖ < 2 * r →
      ContDiffAt ℝ 2 (exteriorVelocity ε μ u t) x)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖x - centroid (μ i) t‖ < 2 * r →
      ‖fderiv ℝ (fderiv ℝ (exteriorVelocity ε μ u t)) x‖ ≤ H t) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
      HasDerivAt (centroid (μ i)) (CentroidDynamics.sourceRate ε μ (exteriorVelocity ε μ u) i t) t ∧
      ∀ x : Plane, ‖x - centroid (μ i) t‖ < r →
        ‖centeredRemainder ε μ u i t x‖ ≤
          ((128 + 256 * (Fintype.card ι : ℝ)) / ell ^ 3) *
            (∑ j, ∫ y : Plane, μ j t y * ‖y - centroid (μ j) t‖ ^ 2) +
              H t * ∫ y : Plane, μ i t y * ‖y - centroid (μ i) t‖ ^ 2 := by
  have hfield : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      u t x = canonicalVelocity (ClusterEnergy.vorticity ε (fun j => μ j t)) x + exteriorVelocity ε μ u t x := by
    intro t _ x
    dsimp only [exteriorVelocity]
    abel
  have hcentroid := CentroidDynamics.centroid_source_dynamics hflow ε μ μ₀ (exteriorVelocity ε μ u)
    htransport h1 hTop hpos hmass hc hμ hu hU hspeed hfield i
  filter_upwards [hcentroid.2.2.1, ae_restrict_mem measurableSet_Ioo] with t hdt ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hp (j : ι) := CentroidDynamics.transported_patch_properties hflow (htransport j)
    (h1 j) (hTop j) (hpos j) (hmass j) ht'
  have herrors := CentroidDynamics.source_error_bounds_at hflow ε μ μ₀ (exteriorVelocity ε μ u)
    htransport h1 hTop hpos hmass hε i ht' hr hell (by linarith) (hs t ht') (hsep t ht') (hV t ht') (hH t ht')
  refine ⟨hdt, fun x hx => ?_⟩
  have hrep := replacement_bound ε (fun j => μ j t) i hε
    (fun j => (hp j).1) (fun j => (hp j).2.1) (fun j => (hp j).2.2.1)
    (fun j => (hp j).2.2.2) hr hell hrl (hs t ht') (hsep t ht') hx
  have heq : centeredRemainder ε μ u i t x = replacementError ε (fun j => μ j t) i x -
      CentroidDynamics.internalError ε μ i t - CentroidDynamics.exteriorError (μ i) (exteriorVelocity ε μ u) t := by
    dsimp only [centeredRemainder]
    rw [hdt.deriv]
    exact source_remainder_eq ε μ u i t (fun j => (hp j).1) (fun j => (hp j).2.1) x
  rw [heq]
  calc
    _ ≤ ‖replacementError ε (fun j => μ j t) i x‖ + ‖CentroidDynamics.internalError ε μ i t‖ +
        ‖CentroidDynamics.exteriorError (μ i) (exteriorVelocity ε μ u) t‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (128 / ell ^ 3) * (∑ j, ∫ y : Plane, μ j t y * ‖y - centroid (μ j) t‖ ^ 2) +
        (256 * (Fintype.card ι : ℝ) / ell ^ 3) * (∑ j, ∫ y : Plane, μ j t y * ‖y - centroid (μ j) t‖ ^ 2) +
        H t * ∫ y : Plane, μ i t y * ‖y - centroid (μ i) t‖ ^ 2 :=
      add_le_add (add_le_add hrep.2 herrors.1) herrors.2
    _ = _ := by ring

end EulerLean.Patch.PointwiseClusterReplacement
