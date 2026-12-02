import EulerLean.Patch.CorrectedEnergyAbsorption

/-!
# Genuine initial corrected-energy bounds

Source: Lemma 3.2's numerical initial variance/deficit hypothesis, page 24,
and Section 7.1, pp.75--77. General initial densities are NOT required to be
disks. The literal translated disks are additionally treated for the first
stage: all moments, self-energy invariance and zero deficits are derived
from actual normalized densities and genuine measure-preserving translations.
No initial energy, centroid, deficit sign or temporal regularity of Omega
is assumed. The rotation correction retains its source positive sign.
-/

noncomputable section
namespace EulerLean.Patch.InitialClusterEnergy

open Set Filter MeasureTheory Euler CorrectedEnergyStatic CorrectedEnergyAbsorption
open LogEnergyIntegrability
open scoped ENNReal Topology

/-- The actual normalized disk translated to the prescribed center. -/
def translatedDensity (η : ℝ) (b x : Plane) : ℝ := DiskDensity.density η (x - b)

theorem translation_measurePreserving (b : Plane) :
    MeasurePreserving (fun x : Plane => x - b) volume volume := by
  simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure Plane) (-b)

theorem memLp_translatedDensity (η : ℝ) (b : Plane) (p : ℝ≥0∞) :
    MemLp (translatedDensity η b) p volume :=
  (DiskDensity.memLp_density η p).comp_measurePreserving (translation_measurePreserving b)

theorem translatedDensity_nonneg_le (η : ℝ) (b x : Plane) :
    0 ≤ translatedDensity η b x ∧ translatedDensity η b x ≤ (Real.pi * η ^ 2)⁻¹ :=
  ⟨DiskDensity.density_nonneg η _, DiskDensity.density_le η _⟩

theorem translatedDensity_zero_of_notMem {η : ℝ} {b x : Plane} (hx : x ∉ Metric.ball b η) :
    translatedDensity η b x = 0 :=
  DiskDensity.density_of_notMem (by simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hx)

theorem support_translatedDensity {η : ℝ} (hη : 0 < η) (b : Plane) :
    Function.support (translatedDensity η b) = Metric.ball b η := by
  ext x
  change x - b ∈ Function.support (DiskDensity.density η) ↔ x ∈ Metric.ball b η
  rw [DiskDensity.support_density hη]
  simp only [Metric.mem_ball, dist_eq_norm, sub_zero]

theorem tsupport_translatedDensity {η : ℝ} (hη : 0 < η) (b : Plane) :
    tsupport (translatedDensity η b) = Metric.closedBall b η := by
  rw [tsupport, support_translatedDensity hη, closure_ball b hη.ne']

theorem hasCompactSupport_translatedDensity {η : ℝ} (hη : 0 < η) (b : Plane) :
    HasCompactSupport (translatedDensity η b) := by
  rw [HasCompactSupport, tsupport_translatedDensity hη]
  exact isCompact_closedBall _ _

/-- Genuine original weighted-disk integrability transfers through the
actual translation before any moment integral is evaluated. -/
theorem integrable_weighted_translated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (η : ℝ) (b : Plane) {F : Plane → E} (hF : Continuous F) :
    Integrable (fun x : Plane => translatedDensity η b x • F x) volume := by
  have hi : Integrable (fun x : Plane => DiskDensity.density η x • F (x + b)) volume :=
    DiskDensity.integrable_density_smul η (hF.comp (continuous_id.add continuous_const))
  apply ((translation_measurePreserving b).integrable_comp_of_integrable hi).congr
  exact Eventually.of_forall fun x => by simp only [translatedDensity, Function.comp_def, sub_add_cancel]

theorem integral_weighted_translated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (η : ℝ) (b : Plane) {F : Plane → E} (hF : Continuous F) :
    (∫ x : Plane, translatedDensity η b x • F x) = ∫ x : Plane, DiskDensity.density η x • F (x + b) := by
  have hi : Integrable (fun x : Plane => DiskDensity.density η x • F (x + b)) volume :=
    DiskDensity.integrable_density_smul η (hF.comp (continuous_id.add continuous_const))
  calc
    _ = ∫ x : Plane, DiskDensity.density η (x - b) • F ((x - b) + b) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp only [translatedDensity, sub_add_cancel]
    _ = _ := integral_sub_right_eq_self (fun x : Plane => DiskDensity.density η x • F (x + b)) b

theorem integral_translatedDensity {η : ℝ} (hη : 0 < η) (b : Plane) :
    (∫ x : Plane, translatedDensity η b x) = 1 := by
  exact (integral_comp_measurePreserving (translation_measurePreserving b)
    (DiskDensity.integrable_density η).aestronglyMeasurable).trans (DiskDensity.integral_density hη)

theorem center_translatedDensity {η : ℝ} (hη : 0 < η) (b : Plane) :
    center (translatedDensity η b) = b := by
  unfold CorrectedEnergyStatic.center
  change (∫ x : Plane, translatedDensity η b x • id x) = b
  rw [integral_weighted_translated η b continuous_id]
  simp_rw [id_eq, smul_add]
  rw [integral_add (DiskDensity.centroid η).1 ((DiskDensity.integrable_density η).smul_const b),
    (DiskDensity.centroid η).2, integral_smul_const, DiskDensity.integral_density hη, one_smul, zero_add]

theorem variance_translatedDensity {η : ℝ} (hη : 0 < η) (b : Plane) :
    Integrable (fun x : Plane => translatedDensity η b x *
      ‖x - center (translatedDensity η b)‖ ^ 2) volume ∧ variance (translatedDensity η b) = η ^ 2 / 2 := by
  have hc := center_translatedDensity hη b
  have hF : Continuous (fun x : Plane => ‖x - b‖ ^ 2) := (continuous_id.sub continuous_const).norm.pow 2
  refine ⟨?_, ?_⟩
  · rw [hc]
    exact integrable_weighted_translated η b hF
  · unfold variance
    rw [hc]
    change (∫ x : Plane, translatedDensity η b x • ‖x - b‖ ^ 2) = _
    rw [integral_weighted_translated η b hF]
    simp only [add_sub_cancel_right, smul_eq_mul]
    simpa only [(DiskDensity.centroid η).2, sub_zero] using (DiskDensity.variance hη).2

/-- True absolute logarithmic integrability precedes the product MP change
of variables that proves exact self-energy translation invariance. -/
theorem selfEnergy_translatedDensity (η : ℝ) (b : Plane) :
    Integrable (LogInteraction.density (translatedDensity η b) (translatedDensity η b)) (volume.prod volume) ∧
      selfEnergy (translatedDensity η b) = selfEnergy (DiskDensity.density η) := by
  have hi := CorrectedEnergyStatic.integrable_disk_interaction η
  have hm := (translation_measurePreserving b).prod (translation_measurePreserving b)
  have heq (q : Plane × Plane) :
      LogInteraction.density (DiskDensity.density η) (DiskDensity.density η) (q.1 - b, q.2 - b) =
        LogInteraction.density (translatedDensity η b) (translatedDensity η b) q := by
    simp only [LogInteraction.density, translatedDensity]
    rw [show (q.1 - b) - (q.2 - b) = q.1 - q.2 by abel]
  have hit := (hm.integrable_comp_of_integrable hi).congr (Eventually.of_forall heq)
  refine ⟨hit, ?_⟩
  rw [LogInteraction.selfEnergy_eq, LogInteraction.selfEnergy_eq]
  unfold LogInteraction.interaction
  have hc := integral_comp_measurePreserving hm hi.aestronglyMeasurable
  exact congrArg Neg.neg ((integral_congr_ae (Eventually.of_forall heq)).symm.trans hc)

theorem deficit_translatedDensity (η : ℝ) (b : Plane) : deficit η (translatedDensity η b) = 0 := by
  rw [deficit, (selfEnergy_translatedDensity η b).2, sub_self]

/-- General source initial data: the literal numerical I+D hypothesis
controls the ACTUAL corrected energy. No disk form or initial-energy bound
is required. Both deficit and variance nonnegativity are proved. -/
theorem general_initial_energy_bound {ι : Type*} [Fintype ι] [LinearOrder ι]
    {η : ℝ} (hη : 0 < η) (ε : ι → ℝ) (μ : ι → Plane → ℝ) (P : Plane → ℝ) (Ω Cinit : ℝ)
    (hε : ∀ i, ε i ^ 2 = 1)
    (hμ1 : ∀ i, MemLp (μ i) 1 volume) (hμT : ∀ i, MemLp (μ i) ⊤ volume)
    (hμpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i x)
    (hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (hmass : ∀ i, (∫ x : Plane, μ i x) = 1) (hεsum : ∑ i, ε i = 0)
    {r ell A : ℝ} (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 8)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (center (μ i)) r → μ i x = 0)
    (hsep : ∀ i j, i ≠ j → ell ≤ ‖center (μ i) - center (μ j)‖)
    (hP : ∀ i x, ‖x - center (μ i)‖ < 2 * r → ContDiffAt ℝ 2 P x)
    (hH : ∀ i x, ‖x - center (μ i)‖ < 2 * r → ‖AdaptedDerivativeBounds.secondDerivative P x‖ ≤ A)
    (hinit : ∀ i, variance (μ i) + deficit η (μ i) ≤ Cinit * η ^ 2) :
    |rigidEnergy η ε μ P Ω| ≤
      (max 0 (16 * (Fintype.card ι : ℝ) / ell ^ 2 + A + |Ω| / 2) + 1 / 2) *
        (Fintype.card ι : ℝ) * Cinit * η ^ 2 := by
  let I := ∑ i, variance (μ i)
  let D := ∑ i, deficit η (μ i)
  let C := 16 * (Fintype.card ι : ℝ) / ell ^ 2 + A + |Ω| / 2
  let Q := rigidEnergy η ε μ P Ω
  have hI : 0 ≤ I := Finset.sum_nonneg fun i _ => integral_nonneg_of_ae
    ((hμpos i).mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => BallRearrangement.deficit_nonneg hη
    (hμ1 i) (hμpos i) (hheight i) (hmass i) (LogarithmicTaylor.ae_support_origin (hs i))
  have hstatic : |Q + (1 / 2 : ℝ) * D| ≤ C * I :=
    rigidEnergy_bound η ε μ P Ω hε hμ1 hμT hμpos hmass hεsum hr hell hrl hs hsep hP hH
  have hsum : I + D ≤ (Fintype.card ι : ℝ) * (Cinit * η ^ 2) := by
    have hh := Finset.sum_le_sum (fun i (_hi : i ∈ Finset.univ) => hinit i)
    simpa only [I, D, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hh
  have hM : 0 ≤ max 0 C := le_max_left _ _
  calc
    _ = |(Q + (1 / 2 : ℝ) * D) - (1 / 2 : ℝ) * D| := by congr 1; dsimp [Q]; ring
    _ ≤ |Q + (1 / 2 : ℝ) * D| + |(1 / 2 : ℝ) * D| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (Q + (1 / 2 : ℝ) * D) ((1 / 2 : ℝ) * D)
    _ ≤ C * I + (1 / 2 : ℝ) * D := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hD)]
      exact add_le_add hstatic le_rfl
    _ ≤ max 0 C * I + (1 / 2 : ℝ) * D :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hI) le_rfl
    _ ≤ (max 0 C + 1 / 2) * (I + D) := by nlinarith [mul_nonneg hM hD]
    _ ≤ (max 0 C + 1 / 2) * ((Fintype.card ι : ℝ) * (Cinit * η ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by dsimp [C]; ring

/-- Literal translated initial disks have exactly zero deficits and
variance eta²/2, yielding the initial O(eta²) bound from the actual static
cluster comparison. All centroids, masses and self-energies were derived. -/
theorem translated_disks_initial_energy_bound {ι : Type*} [Fintype ι] [LinearOrder ι]
    {η : ℝ} (hη : 0 < η) (ε : ι → ℝ) (b : ι → Plane) (P : Plane → ℝ) (Ω : ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hεsum : ∑ i, ε i = 0)
    {r ell A : ℝ} (hηr : η < r) (hell : 0 < ell) (hrl : r ≤ ell / 8)
    (hsep : ∀ i j, i ≠ j → ell ≤ ‖b i - b j‖)
    (hP : ∀ i x, ‖x - b i‖ < 2 * r → ContDiffAt ℝ 2 P x)
    (hH : ∀ i x, ‖x - b i‖ < 2 * r → ‖AdaptedDerivativeBounds.secondDerivative P x‖ ≤ A) :
    |rigidEnergy η ε (fun i => translatedDensity η (b i)) P Ω| ≤
      (16 * (Fintype.card ι : ℝ) / ell ^ 2 + A + |Ω| / 2) *
        (Fintype.card ι : ℝ) * η ^ 2 / 2 := by
  have hs (i : ι) : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (center (translatedDensity η (b i))) r → translatedDensity η (b i) x = 0 := by
    refine Eventually.of_forall fun x hx => ?_
    rw [center_translatedDensity hη] at hx
    exact translatedDensity_zero_of_notMem (fun hin => hx (Metric.ball_subset_ball hηr.le hin))
  have hb := rigidEnergy_bound η ε (fun i => translatedDensity η (b i)) P Ω hε
    (fun i => memLp_translatedDensity η (b i) 1) (fun i => memLp_translatedDensity η (b i) ⊤)
    (fun i => Eventually.of_forall fun x => (translatedDensity_nonneg_le η (b i) x).1)
    (fun i => integral_translatedDensity hη (b i)) hεsum (hη.trans hηr) hell hrl hs
    (fun i j hij => by simpa only [center_translatedDensity hη] using hsep i j hij)
    (fun i x hx => hP i x (by simpa only [center_translatedDensity hη] using hx))
    (fun i x hx => hH i x (by simpa only [center_translatedDensity hη] using hx))
  have hv (i : ι) : variance (translatedDensity η (b i)) = η ^ 2 / 2 := (variance_translatedDensity hη _).2
  simp only [deficit_translatedDensity, Finset.sum_const_zero, mul_zero, add_zero, hv,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
  exact hb.trans_eq (by ring)

end EulerLean.Patch.InitialClusterEnergy
