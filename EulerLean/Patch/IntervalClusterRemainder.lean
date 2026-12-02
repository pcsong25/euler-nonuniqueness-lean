import EulerLean.Patch.PointwiseClusterReplacement
import EulerLean.Patch.IntervalClusterEnergy
import EulerLean.Patch.CenteredRotatingDensity

/-!
# Actual centered velocity remainder on an original positive interval

The SAME physical RLF supplies the original centroid jet. Actual
source-rate algebra, genuine canonical row integrability and the actual
other-patch and centroid Taylor errors give the physical pointwise
remainder bound on [0,T]. No normalized unit-canonical identity or
centroid equation is an input. The supplied neighborhoods describe the
stopped interval; future support improvement remains separate.
-/

noncomputable section
namespace EulerLean.Patch.IntervalClusterRemainder

open Set Filter MeasureTheory Euler TransportMoment PointwiseClusterReplacement
open scoped ENNReal Topology

/-- Literal inverse-rotated physical remainder of the SAME velocity. -/
def rotatedRemainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (i : ι) (t θ : ℝ) (y : Plane) : Plane :=
  (rotation (Circle.exp θ)).symm
    (centeredRemainder ε μ u i t (CenteredRotatingDensity.coordinates (centroid (μ i) t) θ y))

theorem aestronglyMeasurable_centeredRemainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (i : ι) (t : ℝ) (h1 : ∀ j, MemLp (μ j t) 1 volume)
    (hu : AEStronglyMeasurable (u t) volume) :
    AEStronglyMeasurable (centeredRemainder ε μ u i t) volume := by
  have hK (b : Plane) : AEStronglyMeasurable (fun x : Plane => kernel (x - b)) volume :=
    (measurable_kernel.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
  have hreg : AEStronglyMeasurable (pointRegularField ε (fun j => μ j t) i) volume :=
    Finset.aestronglyMeasurable_fun_sum (Finset.univ.erase i) fun j _ =>
      (hK (centroid (μ j) t)).const_smul (ε j)
  have hV : AEStronglyMeasurable (exteriorVelocity ε μ u t) volume :=
    hu.sub (aestronglyMeasurable_canonicalVelocity (ClusterEnergy.memLp_vorticity ε (fun j => μ j t) h1).aestronglyMeasurable)
  have hf : AEStronglyMeasurable (flatFrozenField ε μ u i t) volume :=
    (((hK (centroid (μ i) t)).const_smul (ε i)).add
      (hreg.sub aestronglyMeasurable_const)).add (hV.sub aestronglyMeasurable_const)
  exact ((hu.sub aestronglyMeasurable_const).sub hf).sub
    (((aestronglyMeasurable_canonicalVelocity (h1 i).aestronglyMeasurable).sub
      (hK (centroid (μ i) t))).const_smul (ε i))

theorem aestronglyMeasurable_rotatedRemainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (i : ι) (t θ : ℝ) (h1 : ∀ j, MemLp (μ j t) 1 volume)
    (hu : AEStronglyMeasurable (u t) volume) :
    AEStronglyMeasurable (rotatedRemainder ε μ u i t θ) volume := by
  exact (rotation (Circle.exp θ)).symm.continuous.comp_aestronglyMeasurable
    ((aestronglyMeasurable_centeredRemainder ε μ u i t h1 hu).comp_quasiMeasurePreserving
      (CenteredRotatingDensity.coordinates_measurePreserving (centroid (μ i) t) θ).quasiMeasurePreserving)

theorem norm_rotatedRemainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (i : ι) (t θ : ℝ) (y : Plane) :
    ‖rotatedRemainder ε μ u i t θ y‖ =
      ‖centeredRemainder ε μ u i t (CenteredRotatingDensity.coordinates (centroid (μ i) t) θ y)‖ :=
  (rotation (Circle.exp θ)).symm.norm_map _

theorem centered_remainder_bound_ae {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ} (hT : 0 < T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (htransport : ∀ j, Flow.ExactTransportOn T (μ j) (μ₀ j) X)
    (h1 : ∀ j, MemLp (μ₀ j) 1 volume) (hTop : ∀ j, MemLp (μ₀ j) ⊤ volume)
    (hpos : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ j x)
    (hmass : ∀ j, (∫ x : Plane, μ₀ j x) = 1) (hc : ∀ j, HasCompactSupport (μ₀ j))
    (hμ : ∀ j, AEStronglyMeasurable (Function.uncurry (μ j)) (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u) (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hε : ∀ j, |ε j| = 1) (i : ι) {r ell : ℝ} (H : ℝ → ℝ)
    (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16)
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centroid (μ j) t) r → μ j t x = 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, j ≠ i → ell ≤ ‖centroid (μ i) t - centroid (μ j) t‖)
    (hV : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖x - centroid (μ i) t‖ < 2 * r →
      ContDiffAt ℝ 2 (exteriorVelocity ε μ u t) x)
    (hH : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖x - centroid (μ i) t‖ < 2 * r →
      ‖fderiv ℝ (fderiv ℝ (exteriorVelocity ε μ u t)) x‖ ≤ H t) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (centroid (μ i)) (CentroidDynamics.sourceRate ε μ (exteriorVelocity ε μ u) i t) t ∧
      ∀ x : Plane, ‖x - centroid (μ i) t‖ < r →
        ‖centeredRemainder ε μ u i t x‖ ≤
          ((128 + 256 * (Fintype.card ι : ℝ)) / ell ^ 3) *
            (∑ j, ∫ y : Plane, μ j t y * ‖y - centroid (μ j) t‖ ^ 2) +
              H t * ∫ y : Plane, μ i t y * ‖y - centroid (μ i) t‖ ^ 2 := by
  have hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterEnergy.vorticity ε (fun j => μ j t)) x + exteriorVelocity ε μ u t x := by
    intro t _ x
    dsimp only [exteriorVelocity]
    abel
  have hcentroid := IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
    (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hU hspeed
  filter_upwards [hcentroid.2.2.1,
    hu.prodMk_left.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
    ae_restrict_mem measurableSet_Ioo] with t hdt0 hut ht
  have ht' : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
  have hp (j : ι) := IntervalClusterEnergy.transported_patch_properties hT hflow (htransport j)
    (h1 j) (hTop j) (hpos j) (hmass j) ht'
  have hsrc := CentroidDynamics.sourceRate_eq_centroidRate ε μ u (exteriorVelocity ε μ u)
    (fun j => (hp j).1) (fun j => (hp j).2.1) (fun j => (hp j).2.2.2) hut (hspeed t ht') (hfield t ht') i
  have hdt : HasDerivAt (centroid (μ i))
      (CentroidDynamics.sourceRate ε μ (exteriorVelocity ε μ u) i t) t := by
    rw [hsrc.2.2.2]
    exact hdt0
  have hint := CentroidAveragingError.internal_centroid_error ε (fun j => μ j t) i hε
    (fun j => (hp j).1) (fun j => (hp j).2.1) (fun j => (hp j).2.2.1)
    (fun j => (hp j).2.2.2) hr hell (by linarith) (hs t ht') (hsep t ht')
  have hintEq : (∫ x : Plane, μ i t x • CentroidAveragingError.internalField ε (fun j => μ j t) i x) -
      CentroidAveragingError.pointField ε (fun j => μ j t) i = CentroidDynamics.internalError ε μ i t := by
    rw [hint.2.1]
    simp only [CentroidDynamics.internalError, ClusterImpulse.internalError, CentroidAveragingError.pointField,
      smul_sub, Finset.sum_sub_distrib]
  have herrors : ‖CentroidDynamics.internalError ε μ i t‖ ≤
      (256 * (Fintype.card ι : ℝ) / ell ^ 3) *
        (∑ j, ∫ y : Plane, μ j t y * ‖y - centroid (μ j) t‖ ^ 2) ∧
      ‖CentroidDynamics.exteriorError (μ i) (exteriorVelocity ε μ u) t‖ ≤
        H t * ∫ y : Plane, μ i t y * ‖y - centroid (μ i) t‖ ^ 2 := by
    refine ⟨?_, (CentroidAveragingError.exterior_centroid_error hr (hp i).2.1 (hp i).2.2.1
      (hp i).2.2.2 (hs t ht' i) (hV t ht') (hH t ht')).2⟩
    rw [← hintEq]
    exact hint.2.2.2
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


end EulerLean.Patch.IntervalClusterRemainder
