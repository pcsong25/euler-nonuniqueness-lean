import EulerLean.Foundation.KernelSecondDifference
import EulerLean.Patch.KernelMoment

/-!
# Actual off-source gradient self-interaction cancellation

Source: Lemma 4.2, PDF pp.31--32. The signed density is genuinely L1 and
bounded, and its ACTIVE labels have a positive observer gap. Existing
local singular-kernel integrability proves the unsymmetrized double row
absolutely integrable BEFORE Fubini and the swap. The resulting identity
is one half of the second-kernel DIFFERENCE row. Its singularity cancels,
giving 3/d^4 times the square of total variation, independent of the
L-infinity value, patch radius and boundary self speed.

The final statement uses the actual full iterated real derivative of the
ORIGINAL K, with K=x-perp/|x|^2 and no 1/(2*pi). Every inactive label is
handled before a pole value is identified. The operator difference bound
is derived from the reciprocal formula, not supplied as a hypothesis.

These are fixed-time spatial identities. A transported time derivative,
material-gradient formula, and joint spacetime exterior regularity are
separate obligations; none is assumed or claimed by this leaf.
-/

noncomputable section
namespace EulerLean.Patch.ExteriorGradientSelfInteraction
open Set Filter MeasureTheory Euler KernelSecondOperator KernelSecondDifference KernelMoment
open scoped ENNReal

/-- The unsymmetrized genuine second-derivative self-interaction. -/
def jointDensity (ω : Plane → ℝ) (x : Plane) (p : Plane × Plane) : Plane →L[ℝ] Plane :=
  secondOperator (x-p.1) (interactionDensity ω ω p)

def symmetricDensity (ω : Plane → ℝ) (x : Plane) (p : Plane × Plane) : Plane →L[ℝ] Plane :=
  (secondOperator (x-p.1)-secondOperator (x-p.2)) (interactionDensity ω ω p)

def selfDensity (ω : Plane → ℝ) (x y : Plane) : Plane →L[ℝ] Plane :=
  ω y • secondOperator (x-y) (canonicalVelocity ω y)

theorem integrable_jointDensity {ω : Plane → ℝ} {x : Plane} {d : ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) (hd : 0 < d)
    (hgap : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → d ≤ ‖x-y‖) :
    Integrable (jointDensity ω x) (volume.prod volume) := by
  have hK := integrable_interactionDensity h1 hTop h1
  have hA : AEStronglyMeasurable (fun p : Plane × Plane => secondOperator (x-p.1))
      (volume.prod volume) :=
    (measurable_secondOperator.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
  have hApply : Continuous (fun p : (Plane →L[ℝ] (Plane →L[ℝ] Plane)) × Plane => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm : AEStronglyMeasurable (jointDensity ω x) (volume.prod volume) :=
    hApply.comp_aestronglyMeasurable (hA.prodMk hK.aestronglyMeasurable)
  apply (hK.norm.const_mul (2/d^3)).mono' hm
  have hgf := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Plane))
    (ν := (volume : Measure Plane))).ae hgap
  filter_upwards [hgf] with p hp
  by_cases hw : ω p.1 = 0
  · simp [jointDensity,interactionDensity,hw]
  · calc
      _ ≤ ‖secondOperator (x-p.1)‖*‖interactionDensity ω ω p‖ :=
        (secondOperator (x-p.1)).le_opNorm _
      _ ≤ (2/d^3)*‖interactionDensity ω ω p‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (norm_secondOperator_le _).trans (by gcongr; exact hp hw)

theorem symmetricDensity_eq_add_swap (ω : Plane → ℝ) (x : Plane) (p : Plane × Plane) :
    symmetricDensity ω x p = jointDensity ω x p+jointDensity ω x p.swap := by
  change (secondOperator (x-p.1)-secondOperator (x-p.2)) (interactionDensity ω ω p) =
    secondOperator (x-p.1) (interactionDensity ω ω p)+
      secondOperator (x-p.2) (interactionDensity ω ω p.swap)
  rw [interactionDensity_swap,map_neg,sub_apply,sub_eq_add_neg]

theorem integral_self_eq_half_symmetric {ω : Plane → ℝ} {x : Plane} {d : ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) (hd : 0 < d)
    (hgap : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → d ≤ ‖x-y‖) :
    Integrable (selfDensity ω x) volume ∧
      Integrable (symmetricDensity ω x) (volume.prod volume) ∧
      (∫ y, selfDensity ω x y) = (1/2:ℝ) •
        (∫ p, symmetricDensity ω x p ∂volume.prod volume) := by
  have hJ := integrable_jointDensity h1 hTop hd hgap
  have hK := integrable_interactionDensity h1 hTop h1
  have he : (fun y : Plane => ∫ z : Plane, jointDensity ω x (y,z)) =ᵐ[volume]
      selfDensity ω x := by
    filter_upwards [hK.prod_right_ae] with y hy
    change (∫ z : Plane, secondOperator (x-y) (interactionDensity ω ω (y,z))) = _
    rw [(secondOperator (x-y)).integral_comp_comm hy,
      integral_interactionDensity_right,map_smul]
    rfl
  have hJs : Integrable (fun p : Plane × Plane => jointDensity ω x p.swap)
      (volume.prod volume) := hJ.swap
  have hSum : Integrable (fun p : Plane × Plane => jointDensity ω x p+jointDensity ω x p.swap)
      (volume.prod volume) := by
    apply (hJ.norm.add hJs.norm).mono'
      (hJ.aestronglyMeasurable.add hJs.aestronglyMeasurable)
    exact Eventually.of_forall fun p => norm_add_le _ _
  have hS : Integrable (symmetricDensity ω x) (volume.prod volume) := by
    apply hSum.congr
    filter_upwards with p
    exact (symmetricDensity_eq_add_swap ω x p).symm
  refine ⟨hJ.integral_prod_left.congr he, hS, ?_⟩
  have hsym : (∫ p, symmetricDensity ω x p ∂volume.prod volume) =
      (∫ p, jointDensity ω x p ∂volume.prod volume)+
        (∫ p, jointDensity ω x p ∂volume.prod volume) := by
    simp_rw [symmetricDensity_eq_add_swap]
    rw [integral_add hJ hJs,integral_prod_swap]
  rw [← integral_congr_ae he, ← integral_prod _ hJ,hsym,← two_smul ℝ]
  rw [smul_smul]
  norm_num

theorem norm_symmetricDensity_le {ω : Plane → ℝ} {x y z : Plane} {d : ℝ}
    (hd : 0 < d) (hy : ω y ≠ 0 → d ≤ ‖x-y‖) (hz : ω z ≠ 0 → d ≤ ‖x-z‖) :
    ‖symmetricDensity ω x (y,z)‖ ≤ (6/d^4)*(‖ω y‖*‖ω z‖) := by
  by_cases hwy : ω y = 0
  · simp [symmetricDensity,interactionDensity,hwy]
  by_cases hwz : ω z = 0
  · simp [symmetricDensity,interactionDensity,hwz]
  by_cases he : y = z
  · subst z
    simpa [symmetricDensity] using
      (show (0:ℝ) ≤ (6/d^4)*(‖ω y‖*‖ω y‖) by positivity)
  have hdist : ‖(x-y)-(x-z)‖ = ‖y-z‖ := by
    rw [show (x-y)-(x-z) = -(y-z) by abel,norm_neg]
  have hD := norm_secondOperator_sub_le hd (hy hwy) (hz hwz)
  rw [hdist] at hD
  have hnorm : ‖y-z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
  calc
    _ ≤ ‖secondOperator (x-y)-secondOperator (x-z)‖*‖interactionDensity ω ω (y,z)‖ :=
      (secondOperator (x-y)-secondOperator (x-z)).le_opNorm _
    _ ≤ ((6/d^4)*‖y-z‖)*‖interactionDensity ω ω (y,z)‖ := by gcongr
    _ = _ := by
      rw [interactionDensity,norm_smul,norm_mul,norm_kernel]
      field_simp

theorem norm_integral_self_le {ω : Plane → ℝ} {x : Plane} {d : ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) (hd : 0 < d)
    (hgap : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → d ≤ ‖x-y‖) :
    Integrable (selfDensity ω x) volume ∧
      ‖∫ y, selfDensity ω x y‖ ≤ (3/d^4)*(∫ y, ‖ω y‖)^2 := by
  have hs := integral_self_eq_half_symmetric h1 hTop hd hgap
  have hmass := (memLp_one_iff_integrable.mp h1).norm
  have hprod := hmass.mul_prod hmass
  have hgf := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Plane))
    (ν := (volume : Measure Plane))).ae hgap
  have hgs := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Plane))
    (ν := (volume : Measure Plane))).ae hgap
  have hbound : ∀ᵐ p : Plane × Plane ∂volume.prod volume,
      ‖symmetricDensity ω x p‖ ≤ (6/d^4)*(‖ω p.1‖*‖ω p.2‖) := by
    filter_upwards [hgf,hgs] with p hp hq
    exact norm_symmetricDensity_le hd hp hq
  refine ⟨hs.1, ?_⟩
  rw [hs.2.2,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  calc
    _ ≤ (1/2:ℝ)*(∫ p, ‖symmetricDensity ω x p‖ ∂volume.prod volume) := by
      gcongr
      exact norm_integral_le_integral_norm _
    _ ≤ (1/2:ℝ)*(∫ p : Plane × Plane, (6/d^4)*(‖ω p.1‖*‖ω p.2‖) ∂volume.prod volume) := by
      exact mul_le_mul_of_nonneg_left
        (integral_mono_ae hs.2.1.norm (hprod.const_mul _) hbound) (by norm_num)
    _ = _ := by
      have hm : (∫ p : Plane × Plane, ‖ω p.1‖*‖ω p.2‖ ∂volume.prod volume) =
          (∫ y : Plane, ‖ω y‖)*(∫ y : Plane, ‖ω y‖) := by
        rw [integral_prod _ hprod]
        simp_rw [integral_const_mul]
        exact integral_mul_const _ _
      rw [integral_const_mul,hm]
      ring

/-- The bound for the actual second derivative of the ORIGINAL kernel.
The L-infinity hypothesis is used to justify unsymmetrized singular
integrals; its value does not occur in the quantitative estimate. -/
theorem actual_self_interaction_bound {ω : Plane → ℝ} {x : Plane} {d : ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) (hd : 0 < d)
    (hgap : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → d ≤ ‖x-y‖) :
    Integrable (fun y => ω y • (fderiv ℝ (fderiv ℝ kernel) (x-y))
      (canonicalVelocity ω y)) volume ∧
      ‖∫ y, ω y • (fderiv ℝ (fderiv ℝ kernel) (x-y)) (canonicalVelocity ω y)‖ ≤
        (3/d^4)*(∫ y, ‖ω y‖)^2 := by
  have hb := norm_integral_self_le h1 hTop hd hgap
  have he : (fun y => ω y • (fderiv ℝ (fderiv ℝ kernel) (x-y))
      (canonicalVelocity ω y)) =ᵐ[volume] selfDensity ω x := by
    filter_upwards [hgap] with y hy
    by_cases hw : ω y = 0
    · change ω y • ((fderiv ℝ (fderiv ℝ kernel) (x-y)) (canonicalVelocity ω y)) =
        ω y • (secondOperator (x-y) (canonicalVelocity ω y))
      rw [hw]
      exact (zero_smul ℝ _).trans (zero_smul ℝ _).symm
    · rw [fderiv_fderiv_kernel (norm_pos_iff.mp (hd.trans_le (hy hw)))]
      rfl
  exact ⟨hb.1.congr he.symm, by rw [integral_congr_ae he]; exact hb.2⟩

end EulerLean.Patch.ExteriorGradientSelfInteraction
