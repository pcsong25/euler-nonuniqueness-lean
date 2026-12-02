import EulerLean.Euler.BoundedEulerTimeAverages
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Genuine weighted spacetime testing of the spatial Poisson equation

Actual joint measurability and uniform finite spatial norms give absolute
integrability of both tested densities before Fubini. The pressure equation
already proved at every physical time can then be multiplied by an arbitrary
integrable scalar time weight and integrated. No momentum equation is asserted.
-/

noncomputable section

namespace EulerLean.Euler.PoissonTimeTesting

open Set Filter MeasureTheory BoundedEulerTimeAverages
open scoped ENNReal Topology

theorem integral_norm_product_le {f g : Plane → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x : Plane, ‖f x * g x‖) ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have hm : MemLp (fun x => f x * g x) 1 volume := hg.mul' hf
  have hh := eLpNorm_smul_le_mul_eLpNorm (𝕜 := ℝ) (p := 2) (q := 2) (r := 1)
    (f := g) (φ := f) hg.aestronglyMeasurable hf.aestronglyMeasurable
  have heq : f • g = fun x => f x * g x := rfl
  rw [heq] at hh
  rw [integral_norm_vorticity_eq_eLpNorm_one_toReal hm]
  simpa only [ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hh

/-- Spatial L2 Hölder bounds give absolute joint integrability, without
an assumed Fubini or time-section integrability conclusion. -/
theorem weighted_product_integrable {F : ℝ → Plane → ℝ}
    (hF : AEStronglyMeasurable (Function.uncurry F) (timeMeasure.prod volume))
    {C : ℝ} (_hC : 0 ≤ C)
    (hs : ∀ᵐ t ∂timeMeasure, MemLp (F t) 2 volume ∧ (eLpNorm (F t) 2 volume).toReal ≤ C)
    {a : Plane → ℝ} (ha : MemLp a 2 volume) {h : ℝ → ℝ} (hh : Integrable h timeMeasure) :
    Integrable (fun z : ℝ × Plane => h z.1 * (F z.1 z.2 * a z.2)) (timeMeasure.prod volume) := by
  have hm : AEStronglyMeasurable (fun z : ℝ × Plane => h z.1 * (F z.1 z.2 * a z.2))
      (timeMeasure.prod volume) :=
    hh.aestronglyMeasurable.comp_fst.mul (hF.mul ha.aestronglyMeasurable.comp_snd)
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [hs] with t ht
    exact (ht.1.integrable_mul ha).const_mul (h t)
  · apply ((hh.norm.mul_const C).mul_const (eLpNorm a 2 volume).toReal).mono'
      hm.norm.integral_prod_right'
    filter_upwards [hs] with t ht
    have hb := integral_norm_product_le ht.1 ha
    calc
      ‖∫ x : Plane, ‖h t * (F t x * a x)‖‖ =
          ‖h t‖ * ∫ x : Plane, ‖F t x * a x‖ := by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        simp_rw [norm_mul]
        exact integral_const_mul _ _
      _ ≤ ‖h t‖ * (C * (eLpNorm a 2 volume).toReal) :=
        mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right ht.2 ENNReal.toReal_nonneg))
          (norm_nonneg _)
      _ = _ := by ring

theorem memLp_laplacian_test {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) : MemLp (Laplacian.laplacian ψ) 2 volume := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  have hd := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hψ).2).2
  have hB : Continuous (fderiv ℝ (fderiv ℝ ψ)) := hd.continuous
  have hcompact := (hc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have hm (v : Plane) : MemLp (fun x => fderiv ℝ (fderiv ℝ ψ) x v v) 2 volume := by
    apply ((hB.clm_apply continuous_const).clm_apply continuous_const).memLp_of_hasCompactSupport
    exact hcompact.comp_left (g := fun B : Plane →L[ℝ] Plane →L[ℝ] ℝ => B v v) (by simp)
  convert! (hm 1).add (hm Complex.I) using 1
  funext x
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply]

theorem memLp_hessian_norm_test {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) :
    MemLp (fun x => ‖fderiv ℝ (fderiv ℝ ψ) x‖) 2 volume := by
  have hcont : Continuous (fun x : Plane => ‖fderiv ℝ (fderiv ℝ ψ) x‖) :=
    (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hψ).2).2.continuous.norm
  have hcompact : HasCompactSupport (fun x : Plane => ‖fderiv ℝ (fderiv ℝ ψ) x‖) :=
    ((hc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).comp_left
      (g := fun B : Plane →L[ℝ] Plane →L[ℝ] ℝ => ‖B‖) ContinuousLinearMap.opNorm_zero
  convert! hcont.memLp_of_hasCompactSupport (μ := (volume : Measure Plane))
    (p := (2 : ℝ≥0∞)) hcompact using 1

/-- Both actual densities are absolutely integrable on restricted time
times the entire plane, before their iterated Poisson pairing is integrated. -/
theorem weighted_poisson {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    (hP : JointPoissonPressure u P)
    (hu : AEStronglyMeasurable (Function.uncurry u) (timeMeasure.prod volume))
    {C : ℝ} (_hC : 0 ≤ C)
    (hu4 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (u t) 4 volume ∧ (eLpNorm (u t) 4 volume).toReal ≤ C)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    {h : ℝ → ℝ} (hh : Integrable h timeMeasure) :
    Integrable (fun z : ℝ × Plane => h z.1 * (P z.1 z.2 * Laplacian.laplacian ψ z.2))
        (timeMeasure.prod volume) ∧
      Integrable (fun z : ℝ × Plane => h z.1 *
        fderiv ℝ (fderiv ℝ ψ) z.2 (u z.1 z.2) (u z.1 z.2)) (timeMeasure.prod volume) ∧
      (∫ t, (∫ x : Plane, h t * (P t x * Laplacian.laplacian ψ x +
        fderiv ℝ (fderiv ℝ ψ) x (u t x) (u t x))) ∂timeMeasure) = 0 ∧
      (∫ z : ℝ × Plane, h z.1 * (P z.1 z.2 * Laplacian.laplacian ψ z.2 +
        fderiv ℝ (fderiv ℝ ψ) z.2 (u z.1 z.2) (u z.1 z.2)) ∂(timeMeasure.prod volume)) = 0 := by
  have hsP : ∀ᵐ t ∂timeMeasure, MemLp (P t) 2 volume ∧ (eLpNorm (P t) 2 volume).toReal ≤ 4 * C ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hp := hP.2.2.2 t (Ioo_subset_Icc_self ht)
    exact ⟨hp.1, hp.2.1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ENNReal.toReal_nonneg (hu4 t (Ioo_subset_Icc_self ht)).2 2) (by norm_num))⟩
  have hiP := weighted_product_integrable hP.1.aestronglyMeasurable (by positivity) hsP
    (memLp_laplacian_test hψ hc) hh
  have hsU : ∀ᵐ t ∂timeMeasure, MemLp (fun x => ‖u t x‖ ^ 2) 2 volume ∧
      (eLpNorm (fun x => ‖u t x‖ ^ 2) 2 volume).toReal ≤ C ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h4 := hu4 t (Ioo_subset_Icc_self ht)
    exact ⟨CanonicalFarIntegrability.memLp_norm_square_of_memLp_four h4.1, by
      rw [CanonicalFarIntegrability.eLpNorm_norm_square_toReal_eq]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg h4.2 2⟩
  have hsq : AEStronglyMeasurable (Function.uncurry (fun t x => ‖u t x‖ ^ 2)) (timeMeasure.prod volume) := by
    convert! hu.norm.pow 2 using 1
  have hiU := weighted_product_integrable hsq (sq_nonneg C) hsU
    (memLp_hessian_norm_test hψ hc) hh
  have hB : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
    (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hψ).2).2.continuous
  have hfirst : AEStronglyMeasurable (fun z : ℝ × Plane =>
      fderiv ℝ (fderiv ℝ ψ) z.2 (u z.1 z.2)) (timeMeasure.prod volume) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hB.comp continuous_snd).aestronglyMeasurable.prodMk hu)
  have hH : AEStronglyMeasurable (fun z : ℝ × Plane =>
      fderiv ℝ (fderiv ℝ ψ) z.2 (u z.1 z.2) (u z.1 z.2)) (timeMeasure.prod volume) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hfirst.prodMk hu)
  have hmeas : AEStronglyMeasurable (fun z : ℝ × Plane => h z.1 *
      fderiv ℝ (fderiv ℝ ψ) z.2 (u z.1 z.2) (u z.1 z.2)) (timeMeasure.prod volume) := by
    convert! hh.aestronglyMeasurable.comp_fst.mul hH using 1
  have hiH : Integrable (fun z : ℝ × Plane => h z.1 *
      fderiv ℝ (fderiv ℝ ψ) z.2 (u z.1 z.2) (u z.1 z.2)) (timeMeasure.prod volume) := by
    apply hiU.mono hmeas
    exact Eventually.of_forall fun z => by
      rw [norm_mul, norm_mul]
      have hb := (fderiv ℝ (fderiv ℝ ψ) z.2).le_opNorm (u z.1 z.2)
      have hb' := (fderiv ℝ (fderiv ℝ ψ) z.2 (u z.1 z.2)).le_opNorm (u z.1 z.2)
      have hn : ‖fderiv ℝ (fderiv ℝ ψ) z.2 (u z.1 z.2) (u z.1 z.2)‖ ≤
          ‖u z.1 z.2‖ ^ 2 * ‖fderiv ℝ (fderiv ℝ ψ) z.2‖ := by
        nlinarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (u z.1 z.2))]
      have hpos : 0 ≤ ‖u z.1 z.2‖ ^ 2 * ‖fderiv ℝ (fderiv ℝ ψ) z.2‖ :=
        mul_nonneg (sq_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
      rw [Real.norm_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_left hn (norm_nonneg (h z.1))
  have hzero : (∫ t, (∫ x : Plane, h t * (P t x * Laplacian.laplacian ψ x +
      fderiv ℝ (fderiv ℝ ψ) x (u t x) (u t x))) ∂timeMeasure) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htest := (hP.2.2.2 t (Ioo_subset_Icc_self ht)).2.2 ψ hψ hc
    simp only [Pi.zero_apply]
    rw [integral_const_mul, integral_add htest.1 htest.2.1, htest.2.2]
    ring
  refine ⟨hiP, hiH, hzero, ?_⟩
  have hi : Integrable (fun z : ℝ × Plane => h z.1 * (P z.1 z.2 * Laplacian.laplacian ψ z.2 +
      fderiv ℝ (fderiv ℝ ψ) z.2 (u z.1 z.2) (u z.1 z.2))) (timeMeasure.prod volume) := by
    convert! hiP.add hiH using 1
    funext z
    simp only [mul_add, Pi.add_apply]
  rw [integral_prod _ hi]
  exact hzero

/-- One actual joint pressure is constructed before all integrable time
weights and all spatial tests. The actual constructed field supplies its
joint measurability and uniform genuine L4 bound. -/
theorem exists_constructed_weighted_poisson {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) {R : ℝ}
    (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n)) :
    ∃ P : ℝ → Plane → ℝ,
      JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P ∧
      ∀ h : ℝ → ℝ, Integrable h timeMeasure →
      ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        Integrable (fun z : ℝ × Plane => h z.1 * (P z.1 z.2 * Laplacian.laplacian ψ z.2))
          (timeMeasure.prod volume) ∧
        Integrable (fun z : ℝ × Plane => h z.1 * fderiv ℝ (fderiv ℝ ψ) z.2
          (BoundedEulerFlow.field w₀ R X z.1 z.2) (BoundedEulerFlow.field w₀ R X z.1 z.2))
          (timeMeasure.prod volume) ∧
        (∫ t, (∫ x : Plane, h t * (P t x * Laplacian.laplacian ψ x + fderiv ℝ (fderiv ℝ ψ) x
          (BoundedEulerFlow.field w₀ R X t x) (BoundedEulerFlow.field w₀ R X t x))) ∂timeMeasure) = 0 ∧
        (∫ z : ℝ × Plane, h z.1 * (P z.1 z.2 * Laplacian.laplacian ψ z.2 + fderiv ℝ (fderiv ℝ ψ) z.2
          (BoundedEulerFlow.field w₀ R X z.1 z.2) (BoundedEulerFlow.field w₀ R X z.1 z.2))
          ∂(timeMeasure.prod volume)) = 0 := by
  obtain ⟨P, _, _, _, _, hP, _⟩ := exists_pressure_and_averages h1 hTop hsupport hX
  let M := (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal 3) volume).toReal
  have h4 := memLp_four_field_and_bound h1 hTop hsupport hX (q := 3) (by norm_num) (le_refl M)
  have hU : AEStronglyMeasurable (Function.uncurry (BoundedEulerFlow.field w₀ R X))
      (timeMeasure.prod volume) := by
    rw [← Flow.spacetimeVolume_eq_restrictedTime_prod]
    exact BoundedEulerTransport.velocity_measurable h1 hTop hsupport hX
  refine ⟨P, hP, fun h hh ψ hψ hc => ?_⟩
  exact weighted_poisson hP hU (CanonicalFarIntegrability.l4Bound_pos _ _ _).le h4 hψ hc hh

end EulerLean.Euler.PoissonTimeTesting
