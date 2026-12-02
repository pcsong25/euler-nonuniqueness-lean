import EulerLean.Vortex.FullChartSmooth
import EulerLean.Vortex.ActualSaddle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The actual local forward centered chart

Source: Section 2.1, (2.2)–(2.5), PDF pp. 11–13. The two labeled angles
use logarithms normalized to reference phases `θ₀ ± π/4`. Smoothness and inverse
identities are asserted only where the normalized vectors avoid the branch cut.
-/

noncomputable section

namespace EulerLean.Vortex.ForwardChart

open Set Reconstruction FullChartSmooth

/-- A labeled local angle with a specified reference phase. -/
def normalizedAngle (α : ℝ) (z : Plane) : ℝ :=
  α + (Complex.log (phase (-α) * z)).im

def meanAngle (θ₀ : ℝ) (z w : Plane) : ℝ :=
  (normalizedAngle (θ₀ + Real.pi / 4) z +
    normalizedAngle (θ₀ - Real.pi / 4) w) / 2

/-- Actual source coordinates on the six-real axes/offset space. -/
def forward (θ₀ : ℝ) (q : AxesOffset) : Parameters :=
  ((Intrinsic.A q.1.1 q.1.2, ActualSaddle.U q.1.1 q.1.2,
    ActualSaddle.V q.1.1 q.1.2), (meanAngle θ₀ q.1.1 q.1.2, q.2))

/-- The open smoothness domain of the two normalized logarithms. It can contain
angle aliases; no global injectivity or inverse-on-domain claim is made. -/
def domain (θ₀ : ℝ) : Set AxesOffset :=
  {q | 0 < Intrinsic.A q.1.1 q.1.2 ∧
    phase (-(θ₀ + Real.pi / 4)) * q.1.1 ∈ Complex.slitPlane ∧
      phase (-(θ₀ - Real.pi / 4)) * q.1.2 ∈ Complex.slitPlane}

theorem normalized_polar (α r ψ : ℝ) :
    phase (-α) * ((r : ℂ) * phase ψ) = (r : ℂ) * phase (ψ - α) := by
  calc
    _ = (r : ℂ) * (phase (-α) * phase ψ) := by ring
    _ = _ := by rw [phase_mul]; congr 2; ring

/-- The actual normalized polar vector stays strictly in the right half plane. -/
theorem normalized_polar_mem_slitPlane (α r ψ : ℝ) (hr : 0 < r)
    (hδ : ψ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    phase (-α) * ((r : ℂ) * phase ψ) ∈ Complex.slitPlane := by
  rw [normalized_polar, Complex.mem_slitPlane_iff]
  left
  simpa only [Complex.re_ofReal_mul, phase_re] using
    mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith [hδ.1], hδ.2⟩)

/-- The normalized log angle recovers the chosen real polar angle on its true branch. -/
theorem normalizedAngle_polar (α r ψ : ℝ) (hr : 0 < r)
    (hδ : ψ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    normalizedAngle α ((r : ℂ) * phase ψ) = ψ := by
  have hlo : -Real.pi < (Complex.I * ((ψ - α : ℝ) : ℂ)).im := by
    simpa only [Complex.I_mul_im, Complex.ofReal_re] using
      (show -Real.pi < ψ - α by linarith [hδ.1, Real.pi_pos])
  have hhi : (Complex.I * ((ψ - α : ℝ) : ℂ)).im ≤ Real.pi := by
    simpa only [Complex.I_mul_im, Complex.ofReal_re] using
      (show ψ - α ≤ Real.pi by linarith [hδ.2, Real.pi_pos])
  unfold normalizedAngle
  rw [normalized_polar, Complex.log_ofReal_mul hr (by simp [phase]),
    Complex.add_im, Complex.ofReal_im, zero_add]
  rw [phase, Complex.log_exp hlo hhi]
  simp only [Complex.I_mul_im, Complex.ofReal_re]
  ring

/-- Both source reconstruction phases satisfy strict branch inequalities. -/
theorem source_phase_offsets (θ θ₀ φ : ℝ)
    (hθ : |θ - θ₀| ≤ Real.pi / 8) (hφ : φ ∈ Ioo (0 : ℝ) Real.pi) :
    θ + φ / 2 - (θ₀ + Real.pi / 4) ∈ Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      θ - φ / 2 - (θ₀ - Real.pi / 4) ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
  have ht := abs_le.mp hθ
  constructor <;> constructor <;> linarith [hφ.1, hφ.2, Real.pi_pos]

/-- The requested quantitative argument margin inside the actual arcsine branch. -/
theorem source_arcsin_argument_bound (U V : ℝ)
    (hU : |U| ≤ 1 / 16) (hV : |V| ≤ 1 / 16) :
    |((V - U) / 2) / inverseRadiusRatio ((U + V) / 2)| ≤ 2 / 31 := by
  obtain ⟨hX, hY⟩ := ChartBounds.linear_saddle_bounds U V hU hV
  have hq := inverseRadiusRatio_pos ((U + V) / 2)
  have hqlo := (ChartBounds.inverseRadiusRatio_bounds ((U + V) / 2) hX).1
  rw [abs_div, abs_of_pos hq]
  apply (div_le_iff₀ hq).mpr
  linarith

theorem contDiffAt_normalizedAngle (α : ℝ) (z : Plane)
    (hz : phase (-α) * z ∈ Complex.slitPlane) :
    ContDiffAt ℝ (⊤ : ℕ∞) (normalizedAngle α) z := by
  have hm : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Plane => phase (-α) * w) z :=
    contDiffAt_const.mul contDiffAt_id
  have hl : ContDiffAt ℝ (⊤ : ℕ∞) Complex.log (phase (-α) * z) :=
    (Complex.contDiffAt_log hz).restrict_scalars ℝ
  have hlog := hl.comp z hm
  exact contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp z hlog)

theorem contDiffAt_forward (θ₀ : ℝ) (q : AxesOffset) (hq : q ∈ domain θ₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (forward θ₀) q := by
  have hz0 : q.1.1 ≠ 0 := by
    intro hz
    have h := Complex.slitPlane_ne_zero hq.2.1
    exact h (by rw [hz, mul_zero])
  have hw0 : q.1.2 ≠ 0 := by
    intro hw
    have h := Complex.slitPlane_ne_zero hq.2.2
    exact h (by rw [hw, mul_zero])
  have hz : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : AxesOffset => p.1.1) q :=
    contDiffAt_fst.comp q contDiffAt_fst
  have hw : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : AxesOffset => p.1.2) q :=
    contDiffAt_snd.comp q contDiffAt_fst
  have hξ : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : AxesOffset => p.2) q := contDiffAt_snd
  have hA : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : AxesOffset => Intrinsic.A p.1.1 p.1.2) q := by
    simpa only [Intrinsic.A, Complex.normSq_eq_norm_sq] using
      (hz.norm_sq ℂ).sub (hw.norm_sq ℂ)
  have hR : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : AxesOffset => Intrinsic.R p.1.1 p.1.2) q :=
    (contDiffAt_const.mul (hz.norm ℂ hz0)).mul (hw.norm ℂ hw0)
  have hB : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : AxesOffset => Intrinsic.B p.1.1 p.1.2) q :=
    (contDiffAt_const (c := (2 : ℝ))).mul
      (Complex.reCLM.contDiff.contDiffAt.comp q
        (hz.mul (Complex.conjCLE.contDiff.contDiffAt.comp q hw)))
  have hRpos := Intrinsic.R_pos hz0 hw0
  have hARpos := mul_pos hq.1 hRpos
  have hden := (hA.mul hR).sqrt (ne_of_gt hARpos)
  have hs0 := ne_of_gt (Real.sqrt_pos.mpr hARpos)
  have hX := (hR.sub hA).div hden hs0
  have hY := hB.neg.div hden hs0
  have hα := (contDiffAt_normalizedAngle (θ₀ + Real.pi / 4) q.1.1 hq.2.1).comp q hz
  have hβ := (contDiffAt_normalizedAngle (θ₀ - Real.pi / 4) q.1.2 hq.2.2).comp q hw
  exact (hA.prodMk ((hX.sub hY).prodMk (hX.add hY))).prodMk
    (((hα.add hβ).div_const 2).prodMk hξ)

theorem contDiffOn_forward (θ₀ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (forward θ₀) (domain θ₀) :=
  fun q hq => (contDiffAt_forward θ₀ q hq).contDiffWithinAt

theorem isOpen_domain (θ₀ : ℝ) : IsOpen (domain θ₀) := by
  have hz : Continuous (fun p : AxesOffset => p.1.1) := continuous_fst.comp continuous_fst
  have hw : Continuous (fun p : AxesOffset => p.1.2) := continuous_snd.comp continuous_fst
  have hA : Continuous (fun p : AxesOffset => Intrinsic.A p.1.1 p.1.2) :=
    (Complex.continuous_normSq.comp hz).sub (Complex.continuous_normSq.comp hw)
  exact (isOpen_lt continuous_const hA).inter
    (((continuous_const.mul hz).isOpen_preimage _ Complex.isOpen_slitPlane).inter
      ((continuous_const.mul hw).isOpen_preimage _ Complex.isOpen_slitPlane))

theorem actualY_eq_intrinsicY (z w : Plane)
    (hA : 0 < Intrinsic.A z w) (hR : 0 < Intrinsic.R z w) :
    ActualSaddle.Y z w = intrinsicY z w := by
  unfold ActualSaddle.Y intrinsicY
  rw [sqrt_ratio_eq (Intrinsic.A z w) (Intrinsic.R z w) hA hR]
  field_simp

theorem actualU_eq_intrinsicU (z w : Plane)
    (hA : 0 < Intrinsic.A z w) (hR : 0 < Intrinsic.R z w) :
    ActualSaddle.U z w = intrinsicU z w := by
  unfold ActualSaddle.U intrinsicU
  rw [actualY_eq_intrinsicY z w hA hR]
  rfl

theorem actualV_eq_intrinsicV (z w : Plane)
    (hA : 0 < Intrinsic.A z w) (hR : 0 < Intrinsic.R z w) :
    ActualSaddle.V z w = intrinsicV z w := by
  unfold ActualSaddle.V intrinsicV
  rw [actualY_eq_intrinsicY z w hA hR]
  rfl

/-- The true branch inequalities recover the real common orientation exactly. -/
theorem meanAngle_fromSaddle (A U V θ θ₀ : ℝ) (hA : 0 < A)
    (harg : |(V - U) / 2| < inverseRadiusRatio ((U + V) / 2))
    (hθ : |θ - θ₀| ≤ Real.pi / 8) :
    meanAngle θ₀ (fromSaddle A U V θ).1 (fromSaddle A U V θ).2 = θ := by
  let R := inverseRadius A ((U + V) / 2)
  let φ := inverseAngle ((U + V) / 2) ((V - U) / 2)
  have hR : 0 < R := inverseRadius_pos _ _ hA
  have hφ : φ ∈ Ioo (0 : ℝ) Real.pi := inverseAngle_mem_Ioo _ _ harg
  have hδ := source_phase_offsets θ θ₀ φ hθ hφ
  change (normalizedAngle (θ₀ + Real.pi / 4) (positive A R φ θ) +
    normalizedAngle (θ₀ - Real.pi / 4) (negative A R φ θ)) / 2 = θ
  unfold positive negative
  rw [normalizedAngle_polar _ _ _ (positiveRadius_pos A R hA) hδ.1,
    normalizedAngle_polar _ _ _ (negativeRadius_pos A R hR) hδ.2]
  ring

/-- The inverse really lands inside the open branch domain on the source orientation box. -/
theorem inverseTuple_mem_domain (θ₀ : ℝ) (p : Parameters)
    (hp : p ∈ FullChartSmooth.domain) (hθ : |p.2.1 - θ₀| ≤ Real.pi / 8) :
    inverseTuple p ∈ domain θ₀ := by
  let A := p.1.1
  let R := inverseRadius A ((p.1.2.1 + p.1.2.2) / 2)
  let φ := inverseAngle ((p.1.2.1 + p.1.2.2) / 2) ((p.1.2.2 - p.1.2.1) / 2)
  have hA : 0 < A := hp.1.1
  have hR : 0 < R := inverseRadius_pos _ _ hA
  have hφ : φ ∈ Ioo (0 : ℝ) Real.pi := inverseAngle_mem_Ioo _ _ hp.1.2
  have hδ := source_phase_offsets p.2.1 θ₀ φ hθ hφ
  change 0 < Intrinsic.A (positive A R φ p.2.1) (negative A R φ p.2.1) ∧ _
  refine ⟨by rw [intrinsic_A _ _ _ _ hA hR]; exact hA, ?_, ?_⟩
  · exact normalized_polar_mem_slitPlane _ _ _ (positiveRadius_pos A R hA) hδ.1
  · exact normalized_polar_mem_slitPlane _ _ _ (negativeRadius_pos A R hR) hδ.2

/-- All six forward coordinates recover the actual inverse parameters on the source box. -/
theorem forward_inverseTuple (θ₀ : ℝ) (p : Parameters)
    (hp : p.1 ∈ smallSaddleBox) (hθ : |p.2.1 - θ₀| ≤ Real.pi / 8) :
    forward θ₀ (inverseTuple p) = p := by
  have hd := smallSaddleBox_subset_inverseSaddleDomain hp
  have hU : |p.1.2.1| ≤ 1 / 16 :=
    abs_le.mpr ⟨by linarith [hp.2.1.1], hp.2.1.2⟩
  have hV : |p.1.2.2| ≤ 1 / 16 :=
    abs_le.mpr ⟨by linarith [hp.2.2.1], hp.2.2.2⟩
  let z := (fromSaddle p.1.1 p.1.2.1 p.1.2.2 p.2.1).1
  let w := (fromSaddle p.1.1 p.1.2.1 p.1.2.2 p.2.1).2
  obtain ⟨ha, hu, hv⟩ := fromSaddle_coordinates p.1.1 p.1.2.1 p.1.2.2 p.2.1 hd.1 hU hV
  have hA : 0 < Intrinsic.A z w := by rw [ha]; exact hd.1
  have hR : 0 < Intrinsic.R z w := by
    change 0 < Intrinsic.R (positive _ _ _ _) (negative _ _ _ _)
    rw [intrinsic_R _ _ _ _ hd.1 (inverseRadius_pos _ _ hd.1)]
    exact inverseRadius_pos _ _ hd.1
  change ((Intrinsic.A z w, ActualSaddle.U z w, ActualSaddle.V z w),
    (meanAngle θ₀ z w, p.2.2)) = p
  apply Prod.ext
  · exact Prod.ext ha (Prod.ext ((actualU_eq_intrinsicU z w hA hR).trans hu)
      ((actualV_eq_intrinsicV z w hA hR).trans hv))
  · exact Prod.ext (meanAngle_fromSaddle _ _ _ _ _ hd.1 hd.2 hθ) rfl

/-- The compact image of the actual inverse box at orientation center zero. -/
def baseImage : Set AxesOffset := inverseTuple '' baseBox

theorem isCompact_baseImage : IsCompact baseImage :=
  isCompact_baseBox.image_of_continuousOn
    (contDiffOn_inverseTuple.continuousOn.mono baseBox_subset_domain)

theorem baseImage_subset_domain : baseImage ⊆ domain 0 := by
  rintro q ⟨p, hp, rfl⟩
  apply inverseTuple_mem_domain 0 p (baseBox_subset_domain hp)
  apply abs_le.mpr
  constructor <;> linarith [hp.2.1.1, hp.2.1.2]

/-- Actual first and second forward derivatives are bounded on the compact source
image centered at zero. Uniformity in the center is a separate covariance step. -/
theorem exists_forward_base_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ baseImage,
      ‖fderiv ℝ (forward 0) q‖ + ‖fderiv ℝ (fderiv ℝ (forward 0)) q‖ ≤ C := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (forward 0)) (domain 0) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_domain 0)).mp (contDiffOn_forward 0)).2
  have hdd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ (forward 0))) (domain 0) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_domain 0)).mp hd).2
  obtain ⟨C₁, hC₁⟩ := isCompact_baseImage.exists_bound_of_continuousOn
    (f := fderiv ℝ (forward 0)) (hd.continuousOn.mono baseImage_subset_domain)
  obtain ⟨C₂, hC₂⟩ := isCompact_baseImage.exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ (forward 0))) (hdd.continuousOn.mono baseImage_subset_domain)
  refine ⟨max (C₁ + C₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro q hq
  exact (add_le_add (hC₁ q hq) (hC₂ q hq)).trans (le_max_left _ _)

/-- Physical rotation of both axes and the midpoint offset. -/
def physicalRotation (δ : ℝ) : AxesOffset ≃ₗᵢ[ℝ] AxesOffset where
  toLinearEquiv :=
    (((rotation (Circle.exp δ)).toLinearEquiv).prodCongr
      (rotation (Circle.exp δ)).toLinearEquiv).prodCongr
        (rotation (Circle.exp δ)).toLinearEquiv
  norm_map' q := by
    change max (max ‖(Circle.exp δ : ℂ) * q.1.1‖ ‖(Circle.exp δ : ℂ) * q.1.2‖)
      ‖(Circle.exp δ : ℂ) * q.2‖ = max (max ‖q.1.1‖ ‖q.1.2‖) ‖q.2‖
    simp only [norm_mul, Circle.norm_coe, one_mul]

def parameterRotation (δ : ℝ) : Parameters ≃ₗᵢ[ℝ] Parameters where
  toLinearEquiv := (LinearEquiv.refl ℝ (ℝ × ℝ × ℝ)).prodCongr
    ((LinearEquiv.refl ℝ ℝ).prodCongr (rotation (Circle.exp δ)).toLinearEquiv)
  norm_map' p := by
    change max ‖p.1‖ (max ‖p.2.1‖ ‖(Circle.exp δ : ℂ) * p.2.2‖) =
      max ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖)
    simp only [norm_mul, Circle.norm_coe, one_mul]

theorem physicalRotation_apply (δ : ℝ) (q : AxesOffset) :
    physicalRotation δ q = ((phase δ * q.1.1, phase δ * q.1.2), phase δ * q.2) := by
  change (((Circle.exp δ : ℂ) * q.1.1, (Circle.exp δ : ℂ) * q.1.2),
    (Circle.exp δ : ℂ) * q.2) = _
  have hphase : (Circle.exp δ : ℂ) = phase δ := by
    simp only [Circle.coe_exp, phase, mul_comm]
  rw [hphase]

theorem parameterRotation_apply (δ : ℝ) (p : Parameters) :
    parameterRotation δ p = (p.1, (p.2.1, phase δ * p.2.2)) := by
  change (p.1, (p.2.1, (Circle.exp δ : ℂ) * p.2.2)) = _
  have hphase : (Circle.exp δ : ℂ) = phase δ := by
    simp only [Circle.coe_exp, phase, mul_comm]
  rw [hphase]

theorem normalizedAngle_rotation (α δ : ℝ) (z : Plane) :
    normalizedAngle (α + δ) (phase δ * z) = δ + normalizedAngle α z := by
  have hnormal : phase (-(α + δ)) * (phase δ * z) = phase (-α) * z := by
    rw [← mul_assoc, phase_mul, show -(α + δ) + δ = -α by ring]
  unfold normalizedAngle
  rw [hnormal]
  ring

theorem meanAngle_rotation (δ : ℝ) (z w : Plane) :
    meanAngle δ (phase δ * z) (phase δ * w) = δ + meanAngle 0 z w := by
  unfold meanAngle
  simp only [zero_add, zero_sub]
  rw [add_comm δ (Real.pi / 4), sub_eq_neg_add δ (Real.pi / 4),
    normalizedAngle_rotation, normalizedAngle_rotation]
  ring

/-- The source algebraic shape variables are invariant under actual common rotation. -/
theorem intrinsic_rotation (δ : ℝ) (z w : Plane) :
    Intrinsic.A (phase δ * z) (phase δ * w) = Intrinsic.A z w ∧
      Intrinsic.R (phase δ * z) (phase δ * w) = Intrinsic.R z w ∧
        Intrinsic.B (phase δ * z) (phase δ * w) = Intrinsic.B z w := by
  have hn (v : Plane) : Complex.normSq (phase δ * v) = Complex.normSq v := by
    simp only [Complex.normSq_eq_norm_sq, norm_mul, phase_norm, one_mul]
  have hunit : phase δ * star (phase δ) = 1 := by
    rw [phase_star, phase_mul]
    simp [phase]
  have hcross : (phase δ * z) * star (phase δ * w) = z * star w := by
    calc
      _ = (phase δ * star (phase δ)) * (z * star w) := by rw [star_mul]; ring
      _ = _ := by rw [hunit, one_mul]
  refine ⟨by simp only [Intrinsic.A, hn], ?_, ?_⟩
  · simp only [Intrinsic.R, norm_mul, phase_norm, one_mul]
  · simp only [Intrinsic.B, hcross]

/-- Exact physical-rotation covariance, including the transformed offset and lifted θ. -/
theorem forward_rotation (δ : ℝ) (q : AxesOffset) :
    forward δ (physicalRotation δ q) =
      parameterRotation δ (forward 0 q) + orientationShift δ := by
  obtain ⟨ha, hr, hb⟩ := intrinsic_rotation δ q.1.1 q.1.2
  rw [physicalRotation_apply, parameterRotation_apply]
  simp [forward, ha, orientationShift,
    ActualSaddle.U, ActualSaddle.V, ActualSaddle.X, ActualSaddle.Y, hr, hb,
    meanAngle_rotation, add_comm]

/-- First and second forward derivative norms are independent of the orientation center. -/
theorem forward_derivative_norm_rotation (δ : ℝ) (q : AxesOffset) :
    ‖fderiv ℝ (forward δ) (physicalRotation δ q)‖ +
        ‖fderiv ℝ (fderiv ℝ (forward δ)) (physicalRotation δ q)‖ =
      ‖fderiv ℝ (forward 0) q‖ + ‖fderiv ℝ (fderiv ℝ (forward 0)) q‖ := by
  have h₁r := (physicalRotation δ).norm_iteratedFDeriv_comp_right (forward δ) q 1
  simp only [norm_iteratedFDeriv_one] at h₁r
  have h₂r := (physicalRotation δ).norm_iteratedFDeriv_comp_right (forward δ) q 2
  simp only [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h₂r
  have h₁l := (parameterRotation δ).norm_iteratedFDeriv_comp_left (forward 0) q 1
  simp only [norm_iteratedFDeriv_one] at h₁l
  have h₂l := (parameterRotation δ).norm_iteratedFDeriv_comp_left (forward 0) q 2
  simp only [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h₂l
  have heq : forward δ ∘ physicalRotation δ =
      (fun p => parameterRotation δ (forward 0 p) + orientationShift δ) :=
    funext fun p => forward_rotation δ p
  have hder : fderiv ℝ (forward δ ∘ physicalRotation δ) =
      fderiv ℝ (parameterRotation δ ∘ forward 0) := by
    rw [heq]
    funext p
    exact fderiv_add_const _
  rw [hder] at h₁r h₂r
  exact congrArg₂ (· + ·) (h₁r.symm.trans h₁l) (h₂r.symm.trans h₂l)

/-- Recenter a source parameter vector by physical rotation, including its offset. -/
def recenter (θ₀ : ℝ) (p : Parameters) : Parameters :=
  (p.1, (p.2.1 - θ₀, phase (-θ₀) * p.2.2))

theorem physicalRotation_inverseTuple_recenter (θ₀ : ℝ) (p : Parameters) :
    physicalRotation θ₀ (inverseTuple (recenter θ₀ p)) = inverseTuple p := by
  have haxes := fromSaddle_orientation_shift p.1.1 p.1.2.1 p.1.2.2 (p.2.1 - θ₀) θ₀
  rw [sub_add_cancel] at haxes
  have hunit : phase θ₀ * phase (-θ₀) = 1 := by rw [phase_mul]; simp [phase]
  rw [physicalRotation_apply]
  change ((phase θ₀ * (fromSaddle p.1.1 p.1.2.1 p.1.2.2 (p.2.1 - θ₀)).1,
    phase θ₀ * (fromSaddle p.1.1 p.1.2.1 p.1.2.2 (p.2.1 - θ₀)).2),
      phase θ₀ * (phase (-θ₀) * p.2.2)) =
        (fromSaddle p.1.1 p.1.2.1 p.1.2.2 p.2.1, p.2.2)
  rw [← haxes, ← mul_assoc, hunit, one_mul]

/-- The actual first/second forward-chart bound on the full source image, with
one constant for all orientation centers θ₀. -/
theorem source_box_forward_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ θ₀ : ℝ, ∀ p : Parameters,
      p.1 ∈ smallSaddleBox → |p.2.1 - θ₀| ≤ Real.pi / 8 → ‖p.2.2‖ ≤ 1 / 16 →
        ‖fderiv ℝ (forward θ₀) (inverseTuple p)‖ +
          ‖fderiv ℝ (fderiv ℝ (forward θ₀)) (inverseTuple p)‖ ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := exists_forward_base_derivative_bound
  refine ⟨C, hCpos, ?_⟩
  intro θ₀ p hp hθ hξ
  have hbase : recenter θ₀ p ∈ baseBox := by
    dsimp only [recenter]
    refine ⟨hp, ?_, ?_⟩
    · constructor <;> linarith [(abs_le.mp hθ).1, (abs_le.mp hθ).2]
    · simpa only [Metric.mem_closedBall, dist_zero_right, norm_mul, phase_norm, one_mul]
        using hξ
  have himage : inverseTuple (recenter θ₀ p) ∈ baseImage :=
    ⟨recenter θ₀ p, hbase, rfl⟩
  have hnorm := forward_derivative_norm_rotation θ₀ (inverseTuple (recenter θ₀ p))
  rw [physicalRotation_inverseTuple_recenter] at hnorm
  exact hnorm.le.trans (hC _ himage)

end EulerLean.Vortex.ForwardChart
