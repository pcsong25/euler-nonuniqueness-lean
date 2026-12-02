import EulerLean.Euler.MollifierApproximation
import EulerLean.Euler.WeakIntegrability
import EulerLean.Imported.LeanPDE.CompactParametricRegularity

/-!
# Actual spatial mollification of joint interior tests

Only the spatial variable is convolved with the actual normalized shrinking
bump. Joint real C∞ regularity and the first spacetime derivative follow
from genuine compact-parameter differentiation on one fixed closed unit ball.
One compact set inside the original physical time slab contains every
mollified support. No approximation or PDE identity is assumed.
-/

noncomputable section

namespace EulerLean.Euler.SpatialTestMollification

open Set Filter MeasureTheory MollifierApproximation
open scoped Topology ENNReal

abbrev SpaceTime := ℝ × Plane
abbrev UnitBall := Metric.closedBall (0 : Plane) 1

instance finite_unitBall_comap :
    IsFiniteMeasure ((volume : Measure Plane).comap (Subtype.val : UnitBall → Plane)) := by
  have := IsFiniteMeasureOnCompacts.comap' (volume : Measure Plane)
    (continuous_subtype_val : Continuous (Subtype.val : UnitBall → Plane))
    (MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet)
  infer_instance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def integrand (φ : SpaceTime → E) (n : ℕ) (p : SpaceTime × Plane) : E :=
  mollifier n p.2 • φ (p.1 - (0, p.2))

def mollify [CompleteSpace E] (φ : SpaceTime → E) (n : ℕ) (p : SpaceTime) : E :=
  ∫ z : Plane, integrand φ n (p, z)

theorem mollifier_zero_off_unitBall (n : ℕ) {z : Plane} (hz : z ∉ UnitBall) : mollifier n z = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro h
  apply hz
  exact (Metric.closedBall_subset_closedBall (radius_le_one n)) ((tsupport_mollifier n) ▸ h)

theorem contDiff_integrand {φ : SpaceTime → E}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (integrand φ n) := by
  have hm : ContDiff ℝ (⊤ : ℕ∞) (fun p : SpaceTime × Plane => p.1 - (0, p.2)) := by fun_prop
  exact ((contDiff_mollifier n).comp contDiff_snd).smul (hφ.comp hm)

theorem integral_comap_eq_mollify [CompleteSpace E] (φ : SpaceTime → E) (n : ℕ) (p : SpaceTime) :
    (∫ z : UnitBall, integrand φ n (p, z) ∂((volume : Measure Plane).comap Subtype.val)) =
      mollify φ n p := by
  calc
    _ = ∫ z : Plane in UnitBall, integrand φ n (p, z) :=
      integral_subtype_comap (μ := (volume : Measure Plane))
        Metric.isClosed_closedBall.measurableSet (fun z : Plane => integrand φ n (p, z))
    _ = mollify φ n p := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      simp only [integrand, mollifier_zero_off_unitBall n hz, zero_smul]

theorem contDiff_mollify [CompleteSpace E] {φ : SpaceTime → E}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (mollify φ n) := by
  apply contDiff_infty.mpr
  intro k
  have hi := PDE.contDiff_integral_compact_parametrization
    (μ := (volume : Measure Plane).comap (Subtype.val : UnitBall → Plane))
    (η := (Subtype.val : UnitBall → Plane))
    ((contDiff_integrand hφ n).of_le (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))) continuous_subtype_val
  exact (funext (integral_comap_eq_mollify φ n)) ▸ hi

theorem integrable_integrand [CompleteSpace E] {φ : SpaceTime → E}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (n : ℕ) (p : SpaceTime) :
    Integrable (fun z : Plane => integrand φ n (p, z)) volume := by
  have hs : Continuous (fun x : Plane => φ (p.1, x)) := hφ.continuous.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun z : Plane => mollifier n z • φ (p.1, p.2 - z)) volume :=
    (hasCompactSupport_mollifier n).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (contDiff_mollifier n).continuous (hs.locallyIntegrable (μ := (volume : Measure Plane))) p.2
  simpa only [integrand, Prod.sub_def, sub_zero] using hi

/-- The first derivative is a genuine integral of the actual spacetime
derivative; the translation in space has identity spacetime derivative. -/
theorem hasFDerivAt_mollify [CompleteSpace E] {φ : SpaceTime → E}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (n : ℕ) (p : SpaceTime) :
    HasFDerivAt (mollify φ n) (mollify (fderiv ℝ φ) n p) p := by
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := (contDiff_infty_iff_fderiv.mp hφ).2
  have hd (q : SpaceTime) (z : UnitBall) :
      HasFDerivAt (fun w : SpaceTime => integrand φ n (w, z))
        (integrand (fderiv ℝ φ) n (q, z)) q := by
    have h := (((hφ.differentiable (by simp)) (q - (0, (z : Plane)))).hasFDerivAt.comp q
      ((hasFDerivAt_id q).sub_const (0, (z : Plane)))).const_smul (mollifier n z)
    convert! h using 1
  have hcφ : Continuous (fun q : SpaceTime × UnitBall => integrand φ n (q.1, q.2)) :=
    (contDiff_integrand hφ n).continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hcD : Continuous (fun q : SpaceTime × UnitBall => integrand (fderiv ℝ φ) n (q.1, q.2)) :=
    (contDiff_integrand hD n).continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hi := PDE.hasFDerivAt_integral_of_compact
    (μ := (volume : Measure Plane).comap (Subtype.val : UnitBall → Plane)) hcφ hcD hd p
  have heq := funext (integral_comap_eq_mollify φ n)
  rw [heq, integral_comap_eq_mollify (fderiv ℝ φ) n p] at hi
  exact hi

theorem fderiv_mollify [CompleteSpace E] {φ : SpaceTime → E}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (n : ℕ) :
    fderiv ℝ (mollify φ n) = mollify (fderiv ℝ φ) n :=
  funext fun p => (hasFDerivAt_mollify hφ n p).fderiv

/-- The actual even normalized kernel gives the reflected test formula
used to pair with the momentum residual at its spatial center. -/
theorem mollify_eq_reflected_integral [CompleteSpace E] (φ : SpaceTime → E) (n : ℕ) (t : ℝ) (y : Plane) :
    mollify φ n (t, y) = ∫ x : Plane, mollifier n (x - y) • φ (t, x) := by
  have heq : mollify φ n (t, y) = ∫ x : Plane, mollifier n (y - x) • φ (t, x) := by
    simpa only [mollify, integrand, Prod.sub_def, sub_zero, sub_sub_self] using
      (integral_sub_left_eq_self (fun z : Plane => mollifier n z • φ (t, y - z)) volume y).symm
  rw [heq]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change mollifier n (y - x) • φ (t, x) = mollifier n (x - y) • φ (t, x)
    have hρ : mollifier n (y - x) = mollifier n (x - y) := by
      rw [← neg_sub x y]
      exact (bump n).normed_neg (μ := volume) (x - y)
    rw [hρ]

theorem integrable_reflected_integrand [CompleteSpace E] {φ : SpaceTime → E}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (n : ℕ) (t : ℝ) (y : Plane) :
    Integrable (fun x : Plane => mollifier n (x - y) • φ (t, x)) volume := by
  have hi := ((volume : Measure Plane).measurePreserving_sub_left y).integrable_comp_of_integrable
    (integrable_integrand hφ n (t, y))
  convert! hi using 1
  funext x
  have hρ : mollifier n (y - x) = mollifier n (x - y) := by
    rw [← neg_sub x y]
    exact (bump n).normed_neg (μ := volume) (x - y)
  simp only [integrand, Function.comp_def, Prod.sub_def, sub_zero, sub_sub_self, hρ]

def commonSupport (φ : SpaceTime → E) : Set SpaceTime :=
  (fun q : SpaceTime × Plane => q.1 + (0, q.2)) '' (tsupport φ ×ˢ UnitBall)

omit [NormedSpace ℝ E] in
theorem commonSupport_isCompact {φ : SpaceTime → E} (hc : HasCompactSupport φ) :
    IsCompact (commonSupport φ) :=
  (hc.prod (isCompact_closedBall (0 : Plane) 1)).image (by fun_prop)

theorem commonSupport_subset_slab {φ : SpaceTime → E} (hφ : WeakEquation.IsInteriorTest φ) :
    commonSupport φ ⊆ WeakEquation.spacetimeSlab := by
  rintro p ⟨⟨q, z⟩, ⟨hq, _⟩, rfl⟩
  refine ⟨?_, mem_univ _⟩
  simpa only [Prod.fst_add, add_zero] using (hφ.support_subset hq).1

theorem tsupport_mollify_subset [CompleteSpace E] {φ : SpaceTime → E}
    (hc : HasCompactSupport φ) (n : ℕ) : tsupport (mollify φ n) ⊆ commonSupport φ := by
  apply closure_minimal _ (commonSupport_isCompact hc).isClosed
  intro p hp
  by_contra hnot
  apply hp
  unfold mollify
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun z => by
    change integrand φ n (p, z) = 0
    by_cases hz : z ∈ UnitBall
    · have hzero : φ (p - (0, z)) = 0 := by
        by_contra h
        apply hnot
        exact ⟨(p - (0, z), z), ⟨subset_tsupport φ h, hz⟩, sub_add_cancel _ _⟩
      simp only [integrand, hzero, smul_zero]
    · simp only [integrand, mollifier_zero_off_unitBall n hz, zero_smul]

theorem isInteriorTest_mollify [CompleteSpace E] {φ : SpaceTime → E}
    (hφ : WeakEquation.IsInteriorTest φ) (n : ℕ) : WeakEquation.IsInteriorTest (mollify φ n) :=
  ⟨contDiff_mollify hφ.smooth n,
    (commonSupport_isCompact hφ.compactSupport).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_mollify_subset hφ.compactSupport n),
    (tsupport_mollify_subset hφ.compactSupport n).trans (commonSupport_subset_slab hφ)⟩

theorem exists_common_compact [CompleteSpace E] {φ : SpaceTime → E} (hφ : WeakEquation.IsInteriorTest φ) :
    ∃ K : Set SpaceTime, IsCompact K ∧ K ⊆ WeakEquation.spacetimeSlab ∧
      ∀ n : ℕ, tsupport (mollify φ n) ⊆ K :=
  ⟨commonSupport φ, commonSupport_isCompact hφ.compactSupport, commonSupport_subset_slab hφ,
    tsupport_mollify_subset hφ.compactSupport⟩

end EulerLean.Euler.SpatialTestMollification
