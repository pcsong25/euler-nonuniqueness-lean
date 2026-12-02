import EulerLean.Euler.JointDriftWeakJacobian

/-!
# Uniform mixed norm of the same joint spatial derivative

Auxiliary Sobolev-approximation ingredient for the theorem cited by source
Lemma6.4, printed PDF65–66. The original L1-time/global-Lq-space gradient
norm bounds every SAME-kernel spatial derivative over ALL real times.
No original continuity, uniform-time bound, derivative certificate, new
approximation or flow existence is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.JointDriftMixedGradient
open Set Filter MeasureTheory ContinuousLinearMap JointDriftSmoothing
open scoped ENNReal Topology Convolution

private theorem measurable_section_eLpNorm
    {F : Spacetime → Plane →L[ℝ] Plane} {q : ℝ} (hq : 1 < q)
    (hF : StronglyMeasurable F) :
    Measurable (fun t : ℝ => eLpNorm (fun x : Plane => F (t, x))
      (ENNReal.ofReal q) volume) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hm : Measurable (fun t : ℝ => ∫⁻ x : Plane, ‖F (t, x)‖ₑ ^ q) :=
    (hF.measurable.enorm.pow_const q).lintegral_prod_right
  have hn := hm.pow_const (1 / q)
  simpa only [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le] using hn

private theorem finite_integrated_section_norm
    {F : Spacetime → Plane →L[ℝ] Plane} {q : ℝ}
    (hFq : ∀ᵐ t ∂(volume : Measure ℝ),
      MemLp (fun x : Plane => F (t, x)) (ENNReal.ofReal q) volume)
    (hNI : Integrable (fun t : ℝ =>
      (eLpNorm (fun x : Plane => F (t, x)) (ENNReal.ofReal q) volume).toReal) volume) :
    (∫⁻ t : ℝ, eLpNorm (fun x : Plane => F (t, x)) (ENNReal.ofReal q) volume) =
      ENNReal.ofReal (∫ t : ℝ,
        (eLpNorm (fun x : Plane => F (t, x)) (ENNReal.ofReal q) volume).toReal) ∧
    (∫⁻ t : ℝ, eLpNorm (fun x : Plane => F (t, x)) (ENNReal.ofReal q) volume) < ∞ := by
  have he : ENNReal.ofReal (∫ t : ℝ,
        (eLpNorm (fun x : Plane => F (t, x)) (ENNReal.ofReal q) volume).toReal) =
      ∫⁻ t : ℝ, eLpNorm (fun x : Plane => F (t, x)) (ENNReal.ofReal q) volume := by
    rw [ofReal_integral_eq_lintegral_ofReal hNI
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    apply lintegral_congr_ae
    filter_upwards [hFq] with t ht
    exact ENNReal.ofReal_toReal ht.eLpNorm_ne_top
  exact ⟨he.symm, he ▸ ENNReal.ofReal_lt_top⟩

private theorem spatial_section_minkowski
    {F : Spacetime → Plane →L[ℝ] Plane} {K : Spacetime → ℝ} {q : ℝ}
    (hq : 1 < q) (hF : StronglyMeasurable F) (hK : Continuous K)
    (hKpos : ∀ z, 0 ≤ K z) (t : ℝ) :
    eLpNorm (fun x : Plane => (K ⋆[lsmul ℝ ℝ, volume] F) (t, x))
      (ENNReal.ofReal q) volume ≤
      ∫⁻ z : Spacetime, ENNReal.ofReal (K z) *
        eLpNorm (fun x : Plane => F (t - z.1, x)) (ENNReal.ofReal q) volume := by
  have hm : StronglyMeasurable (fun z : Plane × Spacetime =>
      K z.2 • F (t - z.2.1, z.1 - z.2.2)) :=
    (hK.stronglyMeasurable.comp_measurable measurable_snd).smul
      (hF.comp_measurable (by fun_prop))
  have hM := eLpNorm_integral_le_lintegral_eLpNorm
    (μ := (volume : Measure Plane)) (ν := (volume : Measure Spacetime)) hq.le
    hm.aestronglyMeasurable
  change eLpNorm (fun x : Plane => ∫ z : Spacetime,
    K z • F (t - z.1, x - z.2)) (ENNReal.ofReal q) volume ≤ _
  refine hM.trans_eq ?_
  apply lintegral_congr
  intro z
  rw [show eLpNorm (fun x : Plane => K z • F (t - z.1, x - z.2))
      (ENNReal.ofReal q) volume = ‖K z‖ₑ * eLpNorm
        (fun x : Plane => F (t - z.1, x - z.2)) (ENNReal.ofReal q) volume by
    exact eLpNorm_const_smul (K z) (fun x : Plane => F (t - z.1, x - z.2))
      (ENNReal.ofReal q) volume,
    Real.enorm_of_nonneg (hKpos z)]
  congr 1
  have ht : StronglyMeasurable (fun x : Plane => F (t - z.1, x)) :=
    hF.comp_measurable measurable_prodMk_left
  have htrans : MeasurePreserving (fun x : Plane => x - z.2) volume volume := by
    simpa only [sub_eq_add_neg] using
      measurePreserving_add_right (volume : Measure Plane) (-z.2)
  exact eLpNorm_comp_measurePreserving ht.aestronglyMeasurable htrans

private theorem full_time_kernel_payment
    {N : ℝ → ℝ≥0∞} {K : Spacetime → ℝ}
    (hN : Measurable N) (hK : Measurable K) :
    (∫⁻ t : ℝ, ∫⁻ z : Spacetime, ENNReal.ofReal (K z) * N (t - z.1)) =
      (∫⁻ z : Spacetime, ENNReal.ofReal (K z)) * (∫⁻ t : ℝ, N t) := by
  have hm : Measurable (fun z : ℝ × Spacetime =>
      ENNReal.ofReal (K z.2) * N (z.1 - z.2.1)) :=
    (hK.comp measurable_snd).ennreal_ofReal.mul
      (hN.comp (measurable_fst.sub measurable_snd.fst))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc
    _ = ∫⁻ z : Spacetime, ENNReal.ofReal (K z) * (∫⁻ t : ℝ, N t) := by
      apply lintegral_congr
      intro z
      have ht : Measurable (fun t : ℝ => N (t - z.1)) :=
        hN.comp (measurable_id.sub_const z.1)
      rw [lintegral_const_mul _ ht,
        lintegral_sub_right_eq_self]
    _ = _ := lintegral_mul_const _ hK.ennreal_ofReal

private theorem mixed_lintegral_convolution_bound
    {F : Spacetime → Plane →L[ℝ] Plane} {K : Spacetime → ℝ} {q : ℝ}
    (hq : 1 < q) (hF : StronglyMeasurable F) (hK : Continuous K)
    (hKpos : ∀ z, 0 ≤ K z) (hKI : Integrable K volume)
    (hKone : (∫ z : Spacetime, K z) = 1) :
    (∫⁻ t : ℝ, eLpNorm (fun x : Plane => (K ⋆[lsmul ℝ ℝ, volume] F) (t, x))
      (ENNReal.ofReal q) volume) ≤
      ∫⁻ t : ℝ, eLpNorm (fun x : Plane => F (t, x)) (ENNReal.ofReal q) volume := by
  have hN := measurable_section_eLpNorm hq hF
  have hMass : (∫⁻ z : Spacetime, ENNReal.ofReal (K z)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hKI (Eventually.of_forall hKpos),
      hKone, ENNReal.ofReal_one]
  calc
    _ ≤ ∫⁻ t : ℝ, ∫⁻ z : Spacetime, ENNReal.ofReal (K z) *
        eLpNorm (fun x : Plane => F (t - z.1, x)) (ENNReal.ofReal q) volume :=
      lintegral_mono fun t => spatial_section_minkowski hq hF hK hKpos t
    _ = _ := by
      rw [full_time_kernel_payment hN hK.measurable, hMass, one_mul]

private theorem mixed_bound_of_ae_data
    {F : Spacetime → Plane →L[ℝ] Plane} {K : Spacetime → ℝ} {q : ℝ}
    (hq : 1 < q) (hF : AEStronglyMeasurable F volume)
    (hFq : ∀ᵐ t ∂(volume : Measure ℝ),
      MemLp (fun x : Plane => F (t, x)) (ENNReal.ofReal q) volume)
    (hNI : Integrable (fun t : ℝ =>
      (eLpNorm (fun x : Plane => F (t, x)) (ENNReal.ofReal q) volume).toReal) volume)
    (hLocal : LocallyIntegrable F volume) (hK : Continuous K)
    (hKc : HasCompactSupport K) (hKpos : ∀ z, 0 ≤ K z)
    (hKI : Integrable K volume) (hKone : (∫ z : Spacetime, K z) = 1) :
    (∀ᵐ t ∂(volume : Measure ℝ),
      MemLp (fun x : Plane => (K ⋆[lsmul ℝ ℝ, volume] F) (t, x))
        (ENNReal.ofReal q) volume) ∧
    Integrable (fun t : ℝ => (eLpNorm
      (fun x : Plane => (K ⋆[lsmul ℝ ℝ, volume] F) (t, x))
      (ENNReal.ofReal q) volume).toReal) volume ∧
    (∫ t : ℝ, (eLpNorm (fun x : Plane => (K ⋆[lsmul ℝ ℝ, volume] F) (t, x))
      (ENNReal.ofReal q) volume).toReal) ≤
      ∫ t : ℝ, (eLpNorm (fun x : Plane => F (t, x))
        (ENNReal.ofReal q) volume).toReal := by
  let F0 := hF.mk F
  have hF0 : StronglyMeasurable F0 := hF.stronglyMeasurable_mk
  have he : F =ᵐ[(volume : Measure Spacetime)] F0 := hF.ae_eq_mk
  have heProd : F =ᵐ[((volume : Measure ℝ).prod (volume : Measure Plane))] F0 := by
    simpa only [Measure.volume_eq_prod ℝ Plane] using he
  have heTime := Measure.ae_ae_of_ae_prod heProd
  have heN : (fun t : ℝ => eLpNorm (fun x : Plane => F (t, x))
      (ENNReal.ofReal q) volume) =ᵐ[volume]
      (fun t : ℝ => eLpNorm (fun x : Plane => F0 (t, x))
        (ENNReal.ofReal q) volume) :=
    heTime.mono fun _ ht => eLpNorm_congr_ae ht
  have hConv : (K ⋆[lsmul ℝ ℝ, volume] F) = (K ⋆[lsmul ℝ ℝ, volume] F0) :=
    convolution_congr (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
      (lsmul ℝ ℝ) EventuallyEq.rfl he
  have hB := mixed_lintegral_convolution_bound hq hF0 hK hKpos hKI hKone
  have hBA : (∫⁻ t : ℝ, eLpNorm
      (fun x : Plane => (K ⋆[lsmul ℝ ℝ, volume] F) (t, x))
        (ENNReal.ofReal q) volume) ≤
      ∫⁻ t : ℝ, eLpNorm (fun x : Plane => F (t, x)) (ENNReal.ofReal q) volume := by
    rw [hConv]
    exact hB.trans_eq (lintegral_congr_ae heN).symm
  have hFin := (finite_integrated_section_norm hFq hNI).2
  have hOutFin := hBA.trans_lt hFin
  have hC : Continuous (K ⋆[lsmul ℝ ℝ, volume] F) :=
    hKc.continuous_convolution_left
      (μ := (volume : Measure ℝ).prod (volume : Measure Plane)) (lsmul ℝ ℝ) hK hLocal
  have hOutM := measurable_section_eLpNorm hq hC.stronglyMeasurable
  have hOutAE := ae_lt_top hOutM hOutFin.ne
  have hInM : AEMeasurable (fun t : ℝ => eLpNorm
      (fun x : Plane => F (t, x)) (ENNReal.ofReal q) volume) volume :=
    (measurable_section_eLpNorm hq hF0).aemeasurable.congr heN.symm
  refine ⟨?_, integrable_toReal_of_lintegral_ne_top hOutM.aemeasurable hOutFin.ne, ?_⟩
  · filter_upwards [hOutAE] with t ht
    exact ⟨(hC.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable, ht⟩
  · rw [integral_toReal hOutM.aemeasurable hOutAE,
      integral_toReal hInM (hFq.mono fun _ ht => ht.eLpNorm_lt_top)]
    exact ENNReal.toReal_mono hFin.ne hBA

theorem joint_spatial_mixed_bound {u : ℝ → Plane → Plane}
    {J : ℝ → Plane → Plane →L[ℝ] Plane} {U q : ℝ}
    (hU : 0 ≤ U) (hq : 1 < q)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖u z.1 z.2‖ ≤ U)
    (hJm : AEStronglyMeasurable (Function.uncurry J)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hWeakLp : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      CanonicalWeakGradient.IsWeakJacobian (u t) (J t) ∧
        MemLp (J t) (ENNReal.ofReal q) volume)
    (hNI : Integrable (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
      ((volume : Measure ℝ).restrict (Icc 0 1))) :
    ∀ n : ℕ,
      (∀ᵐ t ∂(volume : Measure ℝ), MemLp
        (fun x : Plane => fderiv ℝ (fun y : Plane => smoothed u n (t, y)) x)
        (ENNReal.ofReal q) volume) ∧
      Integrable (fun t : ℝ => (eLpNorm
        (fun x : Plane => fderiv ℝ (fun y : Plane => smoothed u n (t, y)) x)
        (ENNReal.ofReal q) volume).toReal) volume ∧
      (∫ t : ℝ, (eLpNorm
        (fun x : Plane => fderiv ℝ (fun y : Plane => smoothed u n (t, y)) x)
        (ENNReal.ofReal q) volume).toReal) ≤
        ∫ t in Icc (0 : ℝ) 1, (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal := by
  have hData := JointDriftWeakJacobian.joint_spatial_fderiv hU hq hu hspeed hJm hWeakLp hNI
  have hSmooth := JointDriftSmoothing.joint_smoothing hU hu hspeed
  intro n
  have hKernel := hSmooth.2.1 n
  have hM := mixed_bound_of_ae_data hq hData.1 hData.2.1 hData.2.2.1
    hData.2.2.2.2.1 hKernel.1.continuous hKernel.2.1 hKernel.2.2.1
    hKernel.2.2.2.1 hKernel.2.2.2.2.1
  have hD (t : ℝ) :
      (fun x : Plane => fderiv ℝ (fun y : Plane => smoothed u n (t, y)) x) =
      (fun x : Plane => (JointDriftSmoothing.kernel n ⋆[lsmul ℝ ℝ, volume]
        JointDriftWeakJacobian.extendedJacobian J) (t, x)) :=
    funext fun x => (hData.2.2.2.2.2 n t x).2.2
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hM.1] with t ht
    rw [hD t]
    exact ht
  · apply hM.2.1.congr
    exact Eventually.of_forall fun t => congrArg
      (fun f : Plane → (Plane →L[ℝ] Plane) =>
        (eLpNorm f (ENNReal.ofReal q) volume).toReal) (hD t).symm
  · calc
      _ = ∫ t : ℝ, (eLpNorm
          (fun x : Plane => (JointDriftSmoothing.kernel n ⋆[lsmul ℝ ℝ, volume]
            JointDriftWeakJacobian.extendedJacobian J) (t, x))
          (ENNReal.ofReal q) volume).toReal := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => congrArg
          (fun f : Plane → (Plane →L[ℝ] Plane) =>
            (eLpNorm f (ENNReal.ofReal q) volume).toReal) (hD t)
      _ ≤ _ := hM.2.2
      _ = _ := hData.2.2.2.1

end EulerLean.Euler.JointDriftMixedGradient
