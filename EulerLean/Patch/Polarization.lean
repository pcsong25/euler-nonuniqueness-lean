import EulerLean.Patch.DistanceDistribution
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpOrder

/-!
# Affine planar polarization: geometry and the two-point rearrangement step

Source: the ball-kernel Riesz rearrangement step used on PDF p.75. The affine
line is `(e x).re = c`, for an arbitrary real linear Euclidean isometry `e`;
`c ≥ 0` makes the preferred closed half-plane contain the origin. In particular,
the line need not pass through the origin. Reflection is genuinely isometric
and preserves the physical complex-plane Lebesgue measure.

The four-point inequality below is the binary rearrangement inequality. It
is a single polarization step, not a proof of convergence of iterated
polarizations to a disk or of the full Riesz rearrangement theorem.
-/

noncomputable section
namespace EulerLean.Patch.Polarization

open Set MeasureTheory
open scoped ENNReal

/-- Reflection in the affine vertical line of real coordinate `c`. -/
def coordinateReflection (c : ℝ) (z : Plane) : Plane := (2 * c : ℝ) - star z

@[simp] theorem coordinateReflection_re (c : ℝ) (z : Plane) :
    (coordinateReflection c z).re = 2 * c - z.re := by
  simp [coordinateReflection]

@[simp] theorem coordinateReflection_im (c : ℝ) (z : Plane) :
    (coordinateReflection c z).im = z.im := by
  simp [coordinateReflection]

@[simp] theorem coordinateReflection_involutive (c : ℝ) (z : Plane) :
    coordinateReflection c (coordinateReflection c z) = z := by
  apply Complex.ext <;> simp

theorem coordinateReflection_isometry (c : ℝ) : Isometry (coordinateReflection c) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have he : coordinateReflection c x - coordinateReflection c y = -star (x - y) := by
    simp [coordinateReflection, star_sub]
  rw [he, norm_neg, norm_star]

theorem coordinateReflection_measurePreserving (c : ℝ) :
    MeasurePreserving (coordinateReflection c) volume volume :=
  ((volume : Measure Plane).measurePreserving_sub_left (2 * c : ℝ)).comp
    Complex.conjLIE.measurePreserving

/-- Reflection in the arbitrary affine line `(e z).re = c`. -/
def reflection (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (z : Plane) : Plane :=
  e.symm (coordinateReflection c (e z))

/-- The preferred closed affine half-plane. -/
def halfPlane (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) : Set Plane :=
  {z | (e z).re ≤ c}

@[simp] theorem reflection_involutive (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (z : Plane) :
    reflection e c (reflection e c z) = z := by
  simp [reflection]

theorem reflection_isometry (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) :
    Isometry (reflection e c) :=
  e.symm.isometry.comp ((coordinateReflection_isometry c).comp e.isometry)

/-- The actual affine reflection as a homeomorphism (its own inverse). -/
def reflectionHomeomorph (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) : Plane ≃ₜ Plane where
  toFun := reflection e c
  invFun := reflection e c
  left_inv := reflection_involutive e c
  right_inv := reflection_involutive e c
  continuous_toFun := (reflection_isometry e c).continuous
  continuous_invFun := (reflection_isometry e c).continuous

theorem reflection_measurePreserving (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) :
    MeasurePreserving (reflection e c) volume volume :=
  e.symm.measurePreserving.comp ((coordinateReflection_measurePreserving c).comp
    e.measurePreserving)

theorem measurableSet_halfPlane (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) :
    MeasurableSet (halfPlane e c) :=
  (Complex.continuous_re.comp e.continuous).measurable measurableSet_Iic

@[simp] theorem zero_mem_halfPlane (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) :
    (0 : Plane) ∈ halfPlane e c ↔ 0 ≤ c := by
  simp [halfPlane]

theorem reflection_fixed_of_boundary (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ)
    {z : Plane} (hz : (e z).re = c) : reflection e c z = z := by
  apply e.injective
  simp only [reflection, LinearIsometryEquiv.apply_symm_apply]
  apply Complex.ext
  · simp only [coordinateReflection_re]; linarith
  · simp

/-- For points on the preferred side, the uncrossed distance is no larger. -/
theorem dist_le_dist_reflection (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ)
    {x y : Plane} (hx : x ∈ halfPlane e c) (hy : y ∈ halfPlane e c) :
    dist x y ≤ dist x (reflection e c y) := by
  rw [← e.dist_map x y, ← e.dist_map x (reflection e c y)]
  simp only [reflection, LinearIsometryEquiv.apply_symm_apply, dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    coordinateReflection_re, coordinateReflection_im]
  have hprod : 0 ≤ (c - (e x).re) * (c - (e y).re) :=
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  nlinarith

/-- The near/cross weights of the actual open-ball kernel are ordered. -/
theorem ball_weight_le (e : Plane ≃ₗᵢ[ℝ] Plane) (c r : ℝ)
    {x y : Plane} (hx : x ∈ halfPlane e c) (hy : y ∈ halfPlane e c) :
    (if dist x (reflection e c y) < r then (1 : ℝ) else 0) ≤
      (if dist x y < r then (1 : ℝ) else 0) := by
  split_ifs with hcross hnear hnear
  · exact le_rfl
  · exact (hnear ((dist_le_dist_reflection e c hx hy).trans_lt hcross)).elim
  · norm_num
  · exact le_rfl

/-- Binary rearrangement: equal-side products increase when both pairs are sorted. -/
theorem same_side_products_le (a b d f : ℝ) :
    a * d + b * f ≤ max a b * max d f + min a b * min d f := by
  rcases le_total a b with hab | hba <;> rcases le_total d f with hdf | hfd
  · simp only [max_eq_right hab, min_eq_left hab, max_eq_right hdf, min_eq_left hdf]
    exact le_of_eq (add_comm _ _)
  · simp only [max_eq_right hab, min_eq_left hab, max_eq_left hfd, min_eq_right hfd]
    simpa [add_comm] using mul_add_mul_le_mul_add_mul hab hfd
  · simp only [max_eq_left hba, min_eq_right hba, max_eq_right hdf, min_eq_left hdf]
    simpa [add_comm] using mul_add_mul_le_mul_add_mul hba hdf
  · simp only [max_eq_left hba, min_eq_right hba, max_eq_left hfd, min_eq_right hfd]
    exact le_rfl

/-- The full four-point weighted interaction cannot decrease under sorting.
No sign assumption on the four density values is needed for this algebraic step. -/
theorem four_point_rearrangement (a b d f near cross : ℝ) (hw : cross ≤ near) :
    near * (a * d + b * f) + cross * (a * f + b * d) ≤
      near * (max a b * max d f + min a b * min d f) +
        cross * (max a b * min d f + min a b * max d f) := by
  have hs := same_side_products_le a b d f
  have ha := max_add_min a b
  have hd := max_add_min d f
  have ht : (max a b * max d f + min a b * min d f) +
      (max a b * min d f + min a b * max d f) =
      (a * d + b * f) + (a * f + b * d) := by
    calc
      _ = (max a b + min a b) * (max d f + min d f) := by ring
      _ = _ := by rw [ha, hd]; ring
  have h := mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hs)
  have htt := congrArg (fun z : ℝ => cross * z) ht
  nlinarith


@[simp] theorem reflection_mem_halfPlane (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (z : Plane) :
    reflection e c z ∈ halfPlane e c ↔ c ≤ (e z).re := by
  simp only [halfPlane, mem_ofPred_eq, reflection, LinearIsometryEquiv.apply_symm_apply,
    coordinateReflection_re]
  constructor <;> intro h <;> linarith

theorem reflection_mem_of_not_mem (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) {z : Plane}
    (hz : z ∉ halfPlane e c) : reflection e c z ∈ halfPlane e c := by
  rw [reflection_mem_halfPlane]
  exact le_of_lt (not_le.mp hz)

/-- Sort the two actual density values at each affine reflected pair. -/
def polarized (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (μ : Plane → ℝ) (z : Plane) : ℝ := by
  classical
  exact if z ∈ halfPlane e c then max (μ z) (μ (reflection e c z))
  else min (μ z) (μ (reflection e c z))

theorem polarized_of_mem (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (μ : Plane → ℝ)
    {z : Plane} (hz : z ∈ halfPlane e c) :
    polarized e c μ z = max (μ z) (μ (reflection e c z)) := by
  simp only [polarized, if_pos hz]

theorem polarized_reflection_of_mem (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (μ : Plane → ℝ)
    {z : Plane} (hz : z ∈ halfPlane e c) :
    polarized e c μ (reflection e c z) = min (μ z) (μ (reflection e c z)) := by
  by_cases hr : reflection e c z ∈ halfPlane e c
  · have hb : (e z).re = c := le_antisymm hz ((reflection_mem_halfPlane e c z).mp hr)
    have he := reflection_fixed_of_boundary e c hb
    simp [polarized, he]
  · simp only [polarized, if_neg hr, reflection_involutive, min_comm]

theorem memLp_polarized (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) {μ : Plane → ℝ}
    {p : ℝ≥0∞} (hμ : MemLp μ p volume) : MemLp (polarized e c μ) p volume := by
  classical
  have hσ := hμ.comp_measurePreserving (reflection_measurePreserving e c)
  exact MemLp.piecewise (measurableSet_halfPlane e c)
    ((hμ.sup hσ).restrict _) ((hμ.inf hσ).restrict _)

/-- Sorting preserves the unordered two values, including points on the affine line. -/
theorem pair_composition_sum {β : Type*} [AddCommMonoid β]
    (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (μ : Plane → ℝ)
    (B : ℝ → β) (z : Plane) :
    B (polarized e c μ z) + B (polarized e c μ (reflection e c z)) =
      B (μ z) + B (μ (reflection e c z)) := by
  have hi (x : Plane) (hx : x ∈ halfPlane e c) :
      B (polarized e c μ x) + B (polarized e c μ (reflection e c x)) =
        B (μ x) + B (μ (reflection e c x)) := by
    rw [polarized_of_mem e c μ hx, polarized_reflection_of_mem e c μ hx]
    rcases le_total (μ x) (μ (reflection e c x)) with h | h
    · simp only [max_eq_right h, min_eq_left h, add_comm]
    · simp only [max_eq_left h, min_eq_right h]
  by_cases hz : z ∈ halfPlane e c
  · exact hi z hz
  · simpa only [reflection_involutive, add_comm] using
      hi (reflection e c z) (reflection_mem_of_not_mem e c hz)

/-- The actual integral (and hence mass) is preserved, with integrability proved first. -/
theorem integral_polarized (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) {μ : Plane → ℝ}
    (hμ : MemLp μ 1 volume) :
    Integrable (polarized e c μ) volume ∧ (∫ z : Plane, polarized e c μ z) = ∫ z, μ z := by
  have hp := memLp_one_iff_integrable.mp (memLp_polarized e c hμ)
  have h1 := memLp_one_iff_integrable.mp hμ
  have hσ := reflection_measurePreserving e c
  have hm : MeasurableEmbedding (reflection e c) :=
    (reflectionHomeomorph e c).measurableEmbedding
  have he := integral_congr_ae (μ := (volume : Measure Plane)) (Filter.Eventually.of_forall
    (pair_composition_sum e c μ id))
  simp only [id_eq] at he
  have hps : Integrable (fun z => polarized e c μ (reflection e c z)) volume :=
    hσ.integrable_comp_of_integrable hp
  have hμs : Integrable (fun z => μ (reflection e c z)) volume :=
    hσ.integrable_comp_of_integrable h1
  rw [integral_add hp hps, integral_add h1 hμs,
    hσ.integral_comp hm (polarized e c μ), hσ.integral_comp hm μ] at he
  exact ⟨hp, by simpa only [id_eq] using (show (∫ z, polarized e c μ z) = ∫ z, μ z by linarith)⟩

/-- Four actual pair densities over one reflection orbit. -/
def orbitDensity (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (μ : Plane → ℝ) (r : ℝ)
    (q : Plane × Plane) : ℝ :=
  DistanceDistribution.pairDensity μ r q +
    DistanceDistribution.pairDensity μ r (reflection e c q.1, q.2) +
    DistanceDistribution.pairDensity μ r (q.1, reflection e c q.2) +
    DistanceDistribution.pairDensity μ r (reflection e c q.1, reflection e c q.2)

@[simp] theorem orbitDensity_reflection_left (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ)
    (μ : Plane → ℝ) (r : ℝ) (x y : Plane) :
    orbitDensity e c μ r (reflection e c x, y) = orbitDensity e c μ r (x, y) := by
  simp only [orbitDensity, reflection_involutive]
  ring

@[simp] theorem orbitDensity_reflection_right (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ)
    (μ : Plane → ℝ) (r : ℝ) (x y : Plane) :
    orbitDensity e c μ r (x, reflection e c y) = orbitDensity e c μ r (x, y) := by
  simp only [orbitDensity, reflection_involutive]
  ring


theorem dist_reflection_left (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (x y : Plane) :
    dist (reflection e c x) y = dist x (reflection e c y) := by
  simpa only [reflection_involutive] using
    (reflection_isometry e c).dist_eq x (reflection e c y)

/-- Orbit interaction written using exactly the near and cross ball weights. -/
theorem orbitDensity_eq (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (μ : Plane → ℝ)
    (r : ℝ) (x y : Plane) :
    orbitDensity e c μ r (x, y) =
      (if dist x y < r then (1 : ℝ) else 0) *
        (μ x * μ y + μ (reflection e c x) * μ (reflection e c y)) +
      (if dist x (reflection e c y) < r then (1 : ℝ) else 0) *
        (μ x * μ (reflection e c y) + μ (reflection e c x) * μ y) := by
  have hp (a b : Plane) : DistanceDistribution.pairDensity μ r (a, b) =
      (if dist a b < r then (1 : ℝ) else 0) * (μ a * μ b) := by
    classical
    change (if (a, b) ∈ DistanceDistribution.pairSet r then μ a * μ b else 0) = _
    simp only [DistanceDistribution.pairSet, mem_ofPred_eq, ← dist_eq_norm]
    split_ifs <;> simp
  rw [orbitDensity, hp, hp, hp, hp, dist_reflection_left,
    (reflection_isometry e c).dist_eq]
  ring

theorem orbitDensity_le_polarized_of_mem (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ)
    (μ : Plane → ℝ) (r : ℝ) {x y : Plane}
    (hx : x ∈ halfPlane e c) (hy : y ∈ halfPlane e c) :
    orbitDensity e c μ r (x, y) ≤ orbitDensity e c (polarized e c μ) r (x, y) := by
  rw [orbitDensity_eq, orbitDensity_eq,
    polarized_of_mem e c μ hx, polarized_reflection_of_mem e c μ hx,
    polarized_of_mem e c μ hy, polarized_reflection_of_mem e c μ hy]
  exact four_point_rearrangement _ _ _ _ _ _ (ball_weight_le e c r hx hy)

/-- The four-point inequality holds on every orbit, without a boundary-null shortcut. -/
theorem orbitDensity_le_polarized (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ)
    (μ : Plane → ℝ) (r : ℝ) (q : Plane × Plane) :
    orbitDensity e c μ r q ≤ orbitDensity e c (polarized e c μ) r q := by
  rcases q with ⟨x, y⟩
  by_cases hx : x ∈ halfPlane e c <;> by_cases hy : y ∈ halfPlane e c
  · exact orbitDensity_le_polarized_of_mem e c μ r hx hy
  · simpa only [orbitDensity_reflection_right] using orbitDensity_le_polarized_of_mem
      e c μ r hx (reflection_mem_of_not_mem e c hy)
  · simpa only [orbitDensity_reflection_left] using orbitDensity_le_polarized_of_mem
      e c μ r (reflection_mem_of_not_mem e c hx) hy
  · simpa only [orbitDensity_reflection_left, orbitDensity_reflection_right] using
      orbitDensity_le_polarized_of_mem e c μ r (reflection_mem_of_not_mem e c hx)
        (reflection_mem_of_not_mem e c hy)

/-- All four reflected spatial product integrals are genuinely integrable before averaging. -/
theorem integral_orbitDensity (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ)
    {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) (r : ℝ) :
    Integrable (orbitDensity e c μ r) (volume.prod volume) ∧
      (∫ q : Plane × Plane, orbitDensity e c μ r q ∂(volume.prod volume)) =
        4 * DistanceDistribution.distanceMass μ r := by
  have hi := DistanceDistribution.integrable_pairDensity hμ r
  have hσ := reflection_measurePreserving e c
  have hiMP : MeasurePreserving (id : Plane → Plane) volume volume := MeasurePreserving.id volume
  have hl := hσ.prod hiMP
  have hr := hiMP.prod hσ
  have hb := hσ.prod hσ
  have hli := hl.integrable_comp_of_integrable hi
  have hri := hr.integrable_comp_of_integrable hi
  have hbi := hb.integrable_comp_of_integrable hi
  have hle := hl.integral_comp
    ((reflectionHomeomorph e c).prodCongr (Homeomorph.refl Plane)).measurableEmbedding
    (DistanceDistribution.pairDensity μ r)
  have hre := hr.integral_comp
    ((Homeomorph.refl Plane).prodCongr (reflectionHomeomorph e c)).measurableEmbedding
    (DistanceDistribution.pairDensity μ r)
  have hbe := hb.integral_comp
    ((reflectionHomeomorph e c).prodCongr (reflectionHomeomorph e c)).measurableEmbedding
    (DistanceDistribution.pairDensity μ r)
  simp only [Function.comp_def, Prod.map_def, id_eq] at hli hri hbi hle hre hbe
  have hs1 := integral_add hi hli
  have hs2 := integral_add (hi.add hli) hri
  have hs3 := integral_add ((hi.add hli).add hri) hbi
  simp only [Pi.add_apply] at hs1 hs2 hs3
  refine ⟨((hi.add hli).add hri).add hbi, ?_⟩
  unfold orbitDensity
  rw [hs3, hs2, hs1, hle, hre, hbe]
  change _ = 4 * (∫ q : Plane × Plane, DistanceDistribution.pairDensity μ r q ∂(volume.prod volume))
  ring

/-- Genuine ball-kernel interaction monotonicity under one affine polarization.
Only L1 is needed for this single step; no disk-limit or rearrangement premise occurs. -/
theorem distanceMass_le_polarized (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ)
    {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) (r : ℝ) :
    DistanceDistribution.distanceMass μ r ≤
      DistanceDistribution.distanceMass (polarized e c μ) r := by
  obtain ⟨hi, he⟩ := integral_orbitDensity e c hμ r
  obtain ⟨hpi, hpe⟩ := integral_orbitDensity e c (memLp_polarized e c hμ) r
  have hle := integral_mono hi hpi (orbitDensity_le_polarized e c μ r)
  rw [he, hpe] at hle
  linarith


/-- Every measurable nonnegative observable has the same Lebesgue integral after
one polarization. Infinite integrals are included; no cancellation of infinities is used. -/
theorem lintegral_comp_polarized (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) {μ : Plane → ℝ}
    {p : ℝ≥0∞} (hμ : MemLp μ p volume) (B : ℝ → ℝ≥0∞) (hB : Measurable B) :
    (∫⁻ z : Plane, B (polarized e c μ z)) = ∫⁻ z : Plane, B (μ z) := by
  have hp := memLp_polarized e c hμ
  have hσ := reflection_measurePreserving e c
  have hm := (reflectionHomeomorph e c).measurableEmbedding
  have he : (∫⁻ z : Plane, B (polarized e c μ z) + B (polarized e c μ (reflection e c z))) =
      ∫⁻ z : Plane, B (μ z) + B (μ (reflection e c z)) :=
    lintegral_congr (pair_composition_sum e c μ B)
  have hpB : AEMeasurable (fun z => B (polarized e c μ z)) volume :=
    hB.comp_aemeasurable hp.aestronglyMeasurable.aemeasurable
  have hμB : AEMeasurable (fun z => B (μ z)) volume :=
    hB.comp_aemeasurable hμ.aestronglyMeasurable.aemeasurable
  rw [lintegral_add_left' hpB, lintegral_add_left' hμB,
    hσ.lintegral_comp_emb hm (fun z => B (polarized e c μ z)),
    hσ.lintegral_comp_emb hm (fun z => B (μ z)), ← two_mul, ← two_mul] at he
  exact (ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp he

/-- Genuine equimeasurability: the full pushforward measures of the real density
values coincide. This is stronger than merely preserving the total mass. -/
theorem map_polarized (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) {μ : Plane → ℝ}
    {p : ℝ≥0∞} (hμ : MemLp μ p volume) :
    Measure.map (polarized e c μ) volume = Measure.map μ volume := by
  apply (Measure.ext_iff_lintegral _).mpr
  intro B hB
  rw [lintegral_map' hB.aemeasurable (memLp_polarized e c hμ).aestronglyMeasurable.aemeasurable,
    lintegral_map' hB.aemeasurable hμ.aestronglyMeasurable.aemeasurable]
  exact lintegral_comp_polarized e c hμ B hB


/-- With the origin on the preferred side, reflection moves inside points radially outward. -/
theorem norm_le_norm_reflection (e : Plane ≃ₗᵢ[ℝ] Plane) {c : ℝ} (hc : 0 ≤ c)
    {x : Plane} (hx : x ∈ halfPlane e c) : ‖x‖ ≤ ‖reflection e c x‖ := by
  have h0 : (0 : Plane) ∈ halfPlane e c := (zero_mem_halfPlane e c).mpr hc
  have h := dist_le_dist_reflection e c hx h0
  rw [← dist_reflection_left, dist_zero_right, dist_zero_right] at h
  exact h

/-- Nonnegativity is preserved for the actual AE representative. -/
theorem ae_polarized_nonneg (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) {μ : Plane → ℝ}
    (hμ : ∀ᵐ z ∂volume, 0 ≤ μ z) : ∀ᵐ z ∂volume, 0 ≤ polarized e c μ z := by
  filter_upwards [hμ, (reflection_measurePreserving e c).quasiMeasurePreserving.ae hμ] with z hz hr
  by_cases h : z ∈ halfPlane e c
  · simp only [polarized, if_pos h]
    exact hz.trans (le_max_left _ _)
  · simp only [polarized, if_neg h]
    exact le_min hz hr

/-- A common centered essential support ball is preserved when `0 ∈ H`.
This does not replace the separate convergence argument for iterated polarizations. -/
theorem ae_support_polarized (e : Plane ≃ₗᵢ[ℝ] Plane) {c : ℝ} (hc : 0 ≤ c)
    {μ : Plane → ℝ} (hμ : ∀ᵐ z ∂volume, 0 ≤ μ z) {R : ℝ}
    (hs : ∀ᵐ z ∂volume, z ∉ Metric.closedBall 0 R → μ z = 0) :
    ∀ᵐ z ∂volume, z ∉ Metric.closedBall 0 R → polarized e c μ z = 0 := by
  filter_upwards [hμ, hs, (reflection_measurePreserving e c).quasiMeasurePreserving.ae hμ,
    (reflection_measurePreserving e c).quasiMeasurePreserving.ae hs] with z hz hsz hr hsr
  intro hout
  have hzero := hsz hout
  by_cases h : z ∈ halfPlane e c
  · have hrout : reflection e c z ∉ Metric.closedBall 0 R := by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hout ⊢
      exact hout.trans_le (norm_le_norm_reflection e hc h)
    simp only [polarized, if_pos h, hzero, hsr hrout, max_self]
  · simp only [polarized, if_neg h, hzero, min_eq_left hr]

end EulerLean.Patch.Polarization
