import EulerLean.Patch.Polarization

/-!
# Radial order from actual inward affine polarizations

Two points of different Euclidean radii are exchanged by a genuine
affine reflection whose preferred half-plane strictly contains the origin.
Consequently a continuous function fixed by every such polarization is
radial and nonincreasing in radius. No fixed function or limiting
rearrangement is constructed in this geometric lemma.
-/

noncomputable section

namespace EulerLean.Patch.PolarizationRadial

open Set Filter Polarization
open scoped Topology

theorem exists_inward_reflection {x y : Plane} (hxy : ‖x‖ < ‖y‖) :
    ∃ e : Plane ≃ₗᵢ[ℝ] Plane, ∃ c : ℝ, 0 < c ∧
      (e x).re < c ∧ reflection e c x = y := by
  have hne : y - x ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact (lt_irrefl _ hxy))
  let d := y - x
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr hne
  let q : Circle := ⟨‖d‖⁻¹ • star d, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), norm_star,
      inv_mul_cancel₀ hd.ne'])⟩
  let e := rotation q
  have he : e d = (‖d‖ : ℂ) := by
    change (‖d‖⁻¹ • star d) * d = (‖d‖ : ℂ)
    rw [smul_mul_assoc]
    change ‖d‖⁻¹ • ((starRingEnd ℂ) d * d) = (‖d‖ : ℂ)
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    field_simp
  have hsub : e y - e x = (‖d‖ : ℂ) := by rw [← map_sub]; exact he
  have hre : (e y).re - (e x).re = ‖d‖ := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using congrArg Complex.re hsub
  have him : (e y).im = (e x).im := by
    have hh := congrArg Complex.im hsub
    simp only [Complex.sub_im, Complex.ofReal_im] at hh
    linarith
  let c := ((e x).re + (e y).re) / 2
  have hn : ‖e x‖ < ‖e y‖ := by simpa only [e.norm_map] using hxy
  have hsq : Complex.normSq (e x) < Complex.normSq (e y) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (e x)]
  simp only [Complex.normSq_apply, him] at hsq
  have hc : 0 < c := by
    have hprod : 0 < ((e y).re - (e x).re) * ((e y).re + (e x).re) := by nlinarith
    have hsum : 0 < (e y).re + (e x).re := (mul_pos_iff_of_pos_left (by linarith : 0 < (e y).re - (e x).re)).mp hprod
    dsimp [c]
    linarith
  refine ⟨e, c, hc, by dsimp [c]; linarith, ?_⟩
  apply e.injective
  simp only [reflection, LinearIsometryEquiv.apply_symm_apply]
  apply Complex.ext
  · simp only [coordinateReflection_re, c]
    ring
  · simpa only [coordinateReflection_im] using him.symm

theorem antitone_of_norm_lt {μ : Plane → ℝ}
    (hfix : ∀ e : Plane ≃ₗᵢ[ℝ] Plane, ∀ c : ℝ, 0 < c → polarized e c μ = μ)
    {x y : Plane} (hxy : ‖x‖ < ‖y‖) : μ y ≤ μ x := by
  obtain ⟨e, c, hc, hx, hσ⟩ := exists_inward_reflection hxy
  have heq := congrFun (hfix e c hc) x
  rw [polarized_of_mem e c μ hx.le, hσ] at heq
  exact (le_max_right _ _).trans_eq heq

theorem eq_of_norm_eq {μ : Plane → ℝ} (hμ : Continuous μ)
    (hfix : ∀ e : Plane ≃ₗᵢ[ℝ] Plane, ∀ c : ℝ, 0 < c → polarized e c μ = μ)
    {x y : Plane} (hxy : ‖x‖ = ‖y‖) : μ x = μ y := by
  have hle (x y : Plane) (hxy : ‖x‖ = ‖y‖) : μ y ≤ μ x := by
    by_cases hy : y = 0
    · have hx : x = 0 := norm_eq_zero.mp (by simpa only [hy, norm_zero] using hxy)
      simp only [hy, hx, le_refl]
    have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have ht : Tendsto (fun s : ℝ => μ (s • y)) (𝓝[>] 1) (𝓝 (μ y)) := by
      have hc : Continuous (fun s : ℝ => s • y) := continuous_id.smul continuous_const
      have ht0 : Tendsto (fun s : ℝ => μ (s • y)) (𝓝 (1 : ℝ)) (𝓝 (μ y)) := by
        simpa only [Function.comp_def, one_smul] using (hμ.comp hc).tendsto (1 : ℝ)
      exact ht0.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 1 < s at hs
    apply antitone_of_norm_lt hfix
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ s by linarith [hs]), hxy]
    nlinarith
  exact le_antisymm (hle y x hxy.symm) (hle x y hxy)

theorem antitone_of_norm_le {μ : Plane → ℝ} (hμ : Continuous μ)
    (hfix : ∀ e : Plane ≃ₗᵢ[ℝ] Plane, ∀ c : ℝ, 0 < c → polarized e c μ = μ)
    {x y : Plane} (hxy : ‖x‖ ≤ ‖y‖) : μ y ≤ μ x := by
  rcases lt_or_eq_of_le hxy with h | h
  · exact antitone_of_norm_lt hfix h
  · exact (eq_of_norm_eq hμ hfix h).ge

end EulerLean.Patch.PolarizationRadial
