import EulerLean.Patch.AdaptedSelfInteraction

/-!
# Actual regular-velocity remainder pairing with the adapted power

Source: PDF page 79, the regular remainder before (7.7). Genuine local
calculus gives the WHOLE rho24 derivative power23, including the center.
The original derivative is retained in the actual weighted integral;
a measurable supported extension is used only to prove its integrability.
The final uniform specialization derives its derivative estimates from
the actual point/exterior stream, not a moment-growth or derivative oracle.
-/

noncomputable section
namespace EulerLean.Patch.AdaptedRemainderMoment

open Set Filter MeasureTheory Euler AdaptedRadius AdaptedDerivativeBounds
  RadialSelfMomentKernel HighMomentInterpolation
open scoped ENNReal Topology

/-- The genuine radial derivative and actual F25 correction derivative
give the whole power23 bound on the unit ball, without excluding zero. -/
theorem norm_fderiv_adaptedPower_le {P : Plane → ℝ} {b y : Plane} {θ ε Ω D : ℝ}
    (hq : ContDiffAt ℝ 2 (correction P b θ ε Ω) y) (hD : 0 ≤ D) (hy : ‖y‖ ≤ 1)
    (hF : ‖fderiv ℝ (actualMomentCorrection P b θ ε Ω 12) y‖ ≤ D * ‖y‖ ^ 25) :
    ‖fderiv ℝ (adaptedPower P b θ ε Ω 12) y‖ ≤ (24 + D) * ‖y‖ ^ 23 := by
  have heq : fderiv ℝ (adaptedPower P b θ ε Ω 12) y =
      fderiv ℝ (radialPolynomial 12) y + fderiv ℝ (actualMomentCorrection P b θ ε Ω 12) y := by
    ext v
    rw [AdaptedSelfInteraction.fderiv_adaptedPower_apply hq, add_apply, fderiv_radialPolynomial]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left, Nat.cast_ofNat]
    ring
  have hrad : ‖fderiv ℝ (radialPolynomial 12) y‖ = 24 * ‖y‖ ^ 23 := by
    have hh := norm_fderiv_radialPolynomial (by norm_num : 1 ≤ (12 : ℕ)) y
    norm_num at hh
    exact hh
  have h25 : ‖y‖ ^ 25 ≤ ‖y‖ ^ 23 := by
    have hs : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    calc
      _ = ‖y‖ ^ 23 * ‖y‖ ^ 2 := by rw [← pow_add]
      _ ≤ ‖y‖ ^ 23 * 1 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := mul_one _
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add (le_of_eq hrad)
    (hF.trans (mul_le_mul_of_nonneg_left h25 hD))).trans_eq (by ring))

/-- Actual local C2 and a genuine pointwise derivative bound suffice for
the weighted remainder pairing. No global derivative measurability is
assumed, and the remainder bound is needed only on the density's support. -/
theorem integral_remainder_bound {μ F : Plane → ℝ} {W : Plane → Plane} {R r C E : ℝ}
    (hTop : MemLp μ ⊤ volume) (hpos : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ y)
    (hC : 0 ≤ C) (_hE : 0 ≤ E)
    (hs : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → μ y = 0)
    (hRr : R < r) (hF : ∀ y : Plane, ‖y‖ < r → ContDiffAt ℝ 2 F y)
    (hD : ∀ y : Plane, ‖y‖ < r → ‖fderiv ℝ F y‖ ≤ C * ‖y‖ ^ 23)
    (hW : AEStronglyMeasurable W volume)
    (hWE : ∀ᵐ y ∂(volume : Measure Plane), μ y ≠ 0 → ‖W y‖ ≤ E) :
    Integrable (fun y : Plane => μ y * fderiv ℝ F y (W y)) volume ∧
      |∫ y : Plane, μ y * fderiv ℝ F y (W y)| ≤ C * E * radialMoment μ 23 := by
  let D := (Metric.closedBall (0 : Plane) R).indicator (fderiv ℝ F)
  have hm : AEStronglyMeasurable (fun y : Plane => μ y * D y (W y)) volume :=
    hTop.aestronglyMeasurable.mul ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((AdaptedSelfMomentIntegral.aestronglyMeasurable_supported_fderiv hRr hF).prodMk hW))
  have heq : (fun y : Plane => μ y * D y (W y)) =ᵐ[volume]
      (fun y : Plane => μ y * fderiv ℝ F y (W y)) := by
    filter_upwards [hs] with y hy
    by_cases hin : y ∈ Metric.closedBall (0 : Plane) R
    · simp only [D, indicator_of_mem hin]
    · simp only [hy hin, zero_mul]
  have hmajor := (integrable_radial_moment hTop hs 23).const_mul (C * E)
  have hb : ∀ᵐ y ∂(volume : Measure Plane), ‖μ y * fderiv ℝ F y (W y)‖ ≤ (C * E) * (μ y * ‖y‖ ^ 23) := by
    filter_upwards [hpos, hs, hWE] with y hy hsy hwy
    by_cases hz : μ y = 0
    · simp only [hz, zero_mul, mul_zero, norm_zero, le_refl]
    have hin : y ∈ Metric.closedBall (0 : Plane) R := by_contra fun hn => hz (hsy hn)
    have hyn : ‖y‖ < r :=
      (show ‖y‖ ≤ R by simpa only [Metric.mem_closedBall, dist_zero_right] using hin).trans_lt hRr
    rw [norm_mul, Real.norm_of_nonneg hy]
    exact (mul_le_mul_of_nonneg_left (((fderiv ℝ F y).le_opNorm (W y)).trans
      (mul_le_mul (hD y hyn) (hwy hz) (norm_nonneg _) (by positivity))) hy).trans_eq (by ring)
  refine ⟨hmajor.mono' (hm.congr heq) hb, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hmajor hb).trans_eq (by rw [integral_const_mul]; rfl)

/-- One fixed radius and constant work before ALL actual source centers,
signs, phases, densities and measurable remainder fields. The actual
adapted derivative bound is derived, not supplied. The final numerical
specialization is precisely the eta(1+eta H) scale used before (7.7). -/
theorem source_uniform_remainder_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ell r A0 Ω0 : ℝ} (hell : 0 < ell) (hr : 0 < r) (hrsep : r ≤ ell / 16)
    (hA0 : 0 ≤ A0) (hΩ0 : 0 ≤ Ω0) :
    ∃ R > 0, R ≤ r / 2 ∧ R ≤ ell / 32 ∧ R ≤ 1 ∧ ∃ C > 0,
      ∀ (ε : ι → ℝ) (b : ι → Plane) (i : ι) (Ψ μ : Plane → ℝ) (θ Ω : ℝ),
        (∀ j, |ε j| = 1) → (∀ j, j ≠ i → ell ≤ ‖b i - b j‖) →
        (∀ x : Plane, ‖x - b i‖ < 2 * r → ContDiffAt ℝ 3 Ψ x) →
        (∀ x : Plane, ‖x - b i‖ < 2 * r → ‖secondDerivative Ψ x‖ ≤ A0) → |Ω| ≤ Ω0 →
        MemLp μ 1 volume → MemLp μ ⊤ volume →
        (∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ y) → (∫ y : Plane, μ y) = 1 →
        (∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → μ y = 0) →
        let P := regularPointStream ε b i Ψ
        let F := adaptedPower P (b i) θ (ε i) Ω 12
        (∀ y : Plane, ‖y‖ ≤ R → ContDiffAt ℝ 2 F y ∧ ‖fderiv ℝ F y‖ ≤ C * ‖y‖ ^ 23) ∧
        Integrable (fun y : Plane => μ y * F y) volume ∧ 0 ≤ adaptedMoment μ P (b i) θ (ε i) Ω ∧
        ∀ (W : Plane → Plane) (E : ℝ), 0 ≤ E → AEStronglyMeasurable W volume →
          (∀ᵐ y ∂(volume : Measure Plane), μ y ≠ 0 → ‖W y‖ ≤ E) →
          Integrable (fun y : Plane => μ y * fderiv ℝ F y (W y)) volume ∧
          |∫ y : Plane, μ y * fderiv ℝ F y (W y)| ≤ C * E * radialMoment μ 23 ∧
          |∫ y : Plane, μ y * fderiv ℝ F y (W y)| ≤ C * E * R ^ 2 * radialMoment μ 21 ∧
          |∫ y : Plane, μ y * fderiv ℝ F y (W y)| ≤
            C * E * adaptedMoment μ P (b i) θ (ε i) Ω ^ (7 / 8 : ℝ) ∧
          ∀ Crem η H : ℝ, 0 ≤ Crem → 0 ≤ η → η ≤ 1 → 0 ≤ H → E = Crem * η ^ 2 * (1 + H) →
            |∫ y : Plane, μ y * fderiv ℝ F y (W y)| ≤
              (C * Crem) * η * (1 + η * H) * adaptedMoment μ P (b i) θ (ε i) Ω ^ (7 / 8 : ℝ) := by
  obtain ⟨R0, hR0, hR0r, hR0ell, Cq, hCq, D, hD, hU⟩ :=
    UniformAdaptedBounds.source_uniform_spatial_bounds (ι := ι) (k := 12)
      hell hr hrsep hA0 hΩ0 (by norm_num)
  let T := min R0 1
  let R := T / 2
  let B := ((Real.exp 1) ^ 24) ^ (7 / 8 : ℝ)
  let C0 := 24 + D
  let C := C0 * (1 + B)
  have hT : 0 < T := lt_min hR0 (by norm_num)
  have hR : 0 < R := half_pos hT
  have hRT : R < T := half_lt_self hT
  have hTR0 : T ≤ R0 := min_le_left _ _
  have hT1 : T ≤ 1 := min_le_right _ _
  have hC0 : 0 < C0 := by dsimp only [C0]; linarith
  have hB : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  have hC0C : C0 ≤ C := by dsimp only [C]; nlinarith
  have hC0BC : C0 * B ≤ C := by dsimp only [C]; nlinarith
  have hC : 0 ≤ C := hC0.le.trans hC0C
  refine ⟨R, hR, hRT.le.trans (hTR0.trans hR0r), hRT.le.trans (hTR0.trans hR0ell),
    hRT.le.trans hT1, C, by dsimp only [C]; positivity, ?_⟩
  intro ε b i Ψ μ θ Ω hε hsep hΨ hΨH hΩ h1 hTop hpos hmass hs
  let P := regularPointStream ε b i Ψ
  let F := adaptedPower P (b i) θ (ε i) Ω 12
  have hΨ2 (x : Plane) (hx : ‖x - b i‖ < 2 * r) : ContDiffAt ℝ 2 Ψ x :=
    (hΨ x hx).of_le (by norm_num)
  have hq (y : Plane) (hy : ‖y‖ < r) : ContDiffAt ℝ 2 (correction P (b i) θ (ε i) Ω) y :=
    (UniformAdaptedBounds.uniform_correction_bounds hell hr hrsep hε i hsep hΨ2 hΨH θ Ω hΩ y hy).1
  have hFD (y : Plane) (hy : ‖y‖ < T) : ContDiffAt ℝ 2 F y ∧ ‖fderiv ℝ F y‖ ≤ C0 * ‖y‖ ^ 23 := by
    have hyr : ‖y‖ < r := by linarith [hy.trans_le hTR0]
    have hqy := hq y hyr
    refine ⟨AdaptedSelfInteraction.contDiffAt_adaptedPower_of_correction hqy, ?_⟩
    exact norm_fderiv_adaptedPower_le hqy (zero_le_one.trans hD) (hy.le.trans hT1)
      (hU ε b i Ψ θ Ω hε hsep hΨ2 hΨH hΩ y (hy.trans_le hTR0)).2.2.2.2.2.1
  have hsT : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.ball (0 : Plane) T → μ y = 0 := by
    filter_upwards [hs] with y hy
    intro hout
    apply hy
    intro hin
    exact hout (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hin).trans_lt hRT))
  have hqc : ContinuousOn (correction P (b i) θ (ε i) Ω) (Metric.closedBall (0 : Plane) T) := by
    intro y hy
    have hyn : ‖y‖ ≤ T := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    exact (hq y (by linarith [hyn.trans hTR0])).continuousAt.continuousWithinAt
  have hcomp : ∀ y : Plane, ‖y‖ < T → ‖y‖ ≤ Real.exp 1 * radius P (b i) θ (ε i) Ω y := by
    intro y hy
    have hlow := (hU ε b i Ψ θ Ω hε hsep hΨ2 hΨH hΩ y (hy.trans_le hTR0)).2.2.2.1
    have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
    simpa only [← mul_assoc, he, one_mul] using mul_le_mul_of_nonneg_left hlow (Real.exp_pos 1).le
  have hA := moment_twentyFour_le_adapted hTop hpos (Real.exp_pos 1).le hsT hqc hcomp
  have hApow : 0 ≤ adaptedMoment μ P (b i) θ (ε i) Ω ^ (7 / 8 : ℝ) := Real.rpow_nonneg hA.2.1 _
  have hM23 : 0 ≤ radialMoment μ 23 := integral_nonneg_of_ae (hpos.mono fun y hy => mul_nonneg hy (by positivity))
  have hM21 : 0 ≤ radialMoment μ 21 := integral_nonneg_of_ae (hpos.mono fun y hy => mul_nonneg hy (by positivity))
  have hM24 : 0 ≤ radialMoment μ 24 := integral_nonneg_of_ae (hpos.mono fun y hy => mul_nonneg hy (by positivity))
  have hR2 : R ^ 2 ≤ 1 := by nlinarith [hRT.le.trans hT1]
  have h23 := AdaptedSelfMomentIntegral.radialMoment_twentyThree_le hTop hpos hs
  have h23_21 : radialMoment μ 23 ≤ radialMoment μ 21 :=
    h23.trans ((mul_le_mul_of_nonneg_right hR2 hM21).trans_eq (one_mul _))
  have h21A : radialMoment μ 21 ≤ B * adaptedMoment μ P (b i) θ (ε i) Ω ^ (7 / 8 : ℝ) := by
    calc
      _ ≤ radialMoment μ 24 ^ (7 / 8 : ℝ) := moment_twentyOne_le h1 hTop hpos hmass hs
      _ ≤ ((Real.exp 1) ^ 24 * adaptedMoment μ P (b i) θ (ε i) Ω) ^ (7 / 8 : ℝ) :=
        Real.rpow_le_rpow hM24 hA.2.2 (by norm_num)
      _ = _ := by rw [Real.mul_rpow (by positivity) hA.2.1]
  refine ⟨fun y hy => ⟨(hFD y (hy.trans_lt hRT)).1,
    (hFD y (hy.trans_lt hRT)).2.trans (mul_le_mul_of_nonneg_right hC0C (by positivity))⟩, hA.1, hA.2.1, ?_⟩
  intro W E hE hW hWE
  have hraw := integral_remainder_bound hTop hpos hC0.le hE hs hRT
    (fun y hy => (hFD y hy).1) (fun y hy => (hFD y hy).2) hW hWE
  have hbound1 : |∫ y : Plane, μ y * fderiv ℝ F y (W y)| ≤ C * E * radialMoment μ 23 :=
    hraw.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0C hE) hM23)
  have hbound2 : |∫ y : Plane, μ y * fderiv ℝ F y (W y)| ≤ C * E * R ^ 2 * radialMoment μ 21 := by
    exact (hbound1.trans (mul_le_mul_of_nonneg_left h23 (by positivity))).trans_eq (by ring)
  have hbound3 : |∫ y : Plane, μ y * fderiv ℝ F y (W y)| ≤
      C * E * adaptedMoment μ P (b i) θ (ε i) Ω ^ (7 / 8 : ℝ) := by
    calc
      _ ≤ C0 * E * (B * adaptedMoment μ P (b i) θ (ε i) Ω ^ (7 / 8 : ℝ)) :=
        hraw.2.trans (mul_le_mul_of_nonneg_left (h23_21.trans h21A) (by positivity))
      _ = (C0 * B) * E * adaptedMoment μ P (b i) θ (ε i) Ω ^ (7 / 8 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0BC hE) hApow
  refine ⟨hraw.1, hbound1, hbound2, hbound3, ?_⟩
  intro Crem η H hCrem hη hη1 _hH hscale
  have hnum : η ^ 2 * (1 + H) ≤ η * (1 + η * H) := by nlinarith
  have hEs : E ≤ Crem * η * (1 + η * H) := by
    rw [hscale]
    nlinarith [mul_le_mul_of_nonneg_left hnum hCrem]
  exact (hbound3.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hEs hC) hApow)).trans_eq (by ring)

end EulerLean.Patch.AdaptedRemainderMoment
