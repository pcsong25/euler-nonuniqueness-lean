import EulerLean.Patch.ExteriorTaylorCoefficients
import EulerLean.Patch.ExteriorCoreScaling
import EulerLean.Imported.LeanPDE.CompactParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Genuine time differentiation of fixed-circle Cauchy coefficients

Source PDF p.85. The compact angular parameter supplies an actual local
integrable majorant before differentiation under the circle integral.
The coefficient functional uses the spatial complex derivative, so its
time derivative requires only that derivative's first time jet. No
second derivative of the center or derivative of a subtracted constant
is involved.

The parameter lemma below has genuine jointly continuous field/first-jet
hypotheses, not a coefficient-derivative assumption. Its local exterior
field and actual-centroid application remains a separate composition.
The Cauchy functional is identified with the actual Taylor coefficient
using real differentiability and zero physical divergence/curl. The
weighted derivative sum is proved summable before its estimate. An
eta^4 specialization records the factor supplied by ExteriorCoreScaling;
it does not assert the remaining local-field/centroid composition.
-/

noncomputable section
namespace EulerLean.Patch.ExteriorCoefficientTime
open Set Filter MeasureTheory Metric Complex
open scoped Interval Topology

abbrev Angle := Icc (0 : ℝ) (2 * Real.pi)

theorem hasDerivAt_compact_integral {F D : ℝ → Angle → ℂ}
    (hF : Continuous F.uncurry) (hD : Continuous D.uncurry)
    (hd : ∀ t θ, HasDerivAt (fun s => F s θ) (D t θ) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ θ : Angle, F s θ ∂(volume.comap Subtype.val))
      (∫ θ : Angle, D t θ ∂(volume.comap Subtype.val)) t := by
  let μ : Measure Angle := volume.comap Subtype.val
  let : IsFiniteMeasureOnCompacts μ := IsFiniteMeasureOnCompacts.comap'
    (volume : Measure ℝ) (continuous_subtype_val : Continuous (Subtype.val : Angle → ℝ))
    (MeasurableEmbedding.subtype_coe measurableSet_Icc)
  let : IsFiniteMeasure μ := inferInstance
  let A : ℝ → Angle → ℝ →L[ℝ] ℂ := fun s θ => ContinuousLinearMap.toSpanSingleton ℝ (D s θ)
  have hAc : Continuous A.uncurry :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℂ).continuous.comp hD
  have hmain := PDE.hasFDerivAt_integral_of_compact (μ := μ) hF hAc
    (fun s θ => (hd s θ).hasFDerivAt) t
  have hi : Integrable (A t) μ := by
    simpa only [integrableOn_univ, Function.comp_def, Function.uncurry_apply_pair, id_eq] using
      ((hAc.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_univ)
  convert! hmain.hasDerivAt using 1
  rw [ContinuousLinearMap.integral_apply hi]
  simp only [A, μ, ContinuousLinearMap.toSpanSingleton_apply, one_smul]

theorem integral_compact_eq_circle (f : Plane → Plane) (R : ℝ) :
    (∫ θ : Angle, deriv (circleMap 0 R) θ • f (circleMap 0 R θ)
      ∂(volume.comap Subtype.val)) = ∮ z in C(0, R), f z := by
  rw [circleIntegral_def_Icc]
  exact integral_subtype_comap (μ := (volume : Measure ℝ)) measurableSet_Icc
    (fun θ : ℝ => deriv (circleMap 0 R) θ • f (circleMap 0 R θ))

theorem hasDerivAt_circleIntegral {F D : ℝ → Plane → Plane}
    (hF : Continuous F.uncurry) (hD : Continuous D.uncurry)
    (hd : ∀ t z, HasDerivAt (fun s => F s z) (D t z) t) (R t : ℝ) :
    HasDerivAt (fun s => ∮ z in C(0, R), F s z) (∮ z in C(0, R), D t z) t := by
  have hmap : Continuous (fun p : ℝ × Angle => (p.1, circleMap 0 R p.2)) :=
    continuous_fst.prodMk ((continuous_circleMap 0 R).comp (continuous_subtype_val.comp continuous_snd))
  have hc : Continuous (fun p : ℝ × Angle => deriv (circleMap 0 R) p.2) := by
    simp only [deriv_circleMap]
    exact ((continuous_circleMap 0 R).comp (continuous_subtype_val.comp continuous_snd)).mul continuous_const
  let Fθ : ℝ → Angle → ℂ := fun s θ => deriv (circleMap 0 R) θ • F s (circleMap 0 R θ)
  let Dθ : ℝ → Angle → ℂ := fun s θ => deriv (circleMap 0 R) θ • D s (circleMap 0 R θ)
  have hFθ : Continuous Fθ.uncurry := hc.smul (hF.comp hmap)
  have hDθ : Continuous Dθ.uncurry := hc.smul (hD.comp hmap)
  have hi := hasDerivAt_compact_integral (F := Fθ) (D := Dθ) hFθ hDθ
    (fun s θ => HasDerivAt.const_smul (deriv (circleMap 0 R) θ) (hd s (circleMap 0 R θ))) t
  simpa only [Fθ, Dθ, integral_compact_eq_circle] using hi

def coefficient (R : ℝ) (n : ℕ) (G : Plane → Plane) : ℂ :=
  star (((n + 1 : ℕ) : ℂ)⁻¹ * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
    (∮ z in C(0, R), (1 / z ^ (n + 1)) * G z)))

theorem circleIntegrable_kernel {G : Plane → Plane} (hG : Continuous G)
    {R : ℝ} (hR : 0 < R) (n : ℕ) :
    CircleIntegrable (fun z => (1 / z ^ (n + 1)) * G z) 0 R := by
  apply ContinuousOn.circleIntegrable hR.le
  apply (continuousOn_const.div (continuousOn_id.pow _) ?_).mul hG.continuousOn
  intro z hz
  change z ^ (n + 1) ≠ 0
  apply pow_ne_zero
  have hn : ‖z‖ = R := by simpa only [mem_sphere_iff_norm, sub_zero] using hz
  exact norm_ne_zero_iff.mp (by rw [hn]; exact ne_of_gt hR)

theorem hasDerivAt_kernel_integral {G D : ℝ → Plane → Plane}
    (hG : Continuous G.uncurry) (hD : Continuous D.uncurry)
    (hd : ∀ t z, HasDerivAt (fun s => G s z) (D t z) t)
    {R : ℝ} (hR : 0 < R) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => ∮ z in C(0, R), (1 / z ^ (n + 1)) * G s z)
      (∮ z in C(0, R), (1 / z ^ (n + 1)) * D t z) t := by
  have hn (θ : ℝ) : circleMap 0 R θ ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_circleMap_zero, abs_of_pos hR]
    exact ne_of_gt hR
  let w : ℝ → ℂ := fun θ => deriv (circleMap 0 R) θ * (1 / (circleMap 0 R θ) ^ (n + 1))
  have hw : Continuous w := by
    simp only [w, deriv_circleMap]
    exact ((continuous_circleMap 0 R).mul continuous_const).mul
      (continuous_const.div ((continuous_circleMap 0 R).pow _) (fun θ => pow_ne_zero _ (hn θ)))
  have hmap : Continuous (fun p : ℝ × Angle => (p.1, circleMap 0 R p.2)) :=
    continuous_fst.prodMk ((continuous_circleMap 0 R).comp (continuous_subtype_val.comp continuous_snd))
  have hw' : Continuous (fun p : ℝ × Angle => w p.2) :=
    hw.comp (continuous_subtype_val.comp continuous_snd)
  let Fθ : ℝ → Angle → ℂ := fun s θ => w θ * G s (circleMap 0 R θ)
  let Dθ : ℝ → Angle → ℂ := fun s θ => w θ * D s (circleMap 0 R θ)
  have hi := hasDerivAt_compact_integral (F := Fθ) (D := Dθ)
    (hw'.mul (hG.comp hmap)) (hw'.mul (hD.comp hmap))
    (fun s θ => (hd s (circleMap 0 R θ)).const_mul (w θ)) t
  have heq (F : Plane → Plane) :
      (∫ θ : Angle, w θ * F (circleMap 0 R θ) ∂(volume.comap Subtype.val)) =
        ∮ z in C(0, R), (1 / z ^ (n + 1)) * F z := by
    rw [← integral_compact_eq_circle]
    apply integral_congr_ae
    filter_upwards [] with θ
    simp only [w, smul_eq_mul, mul_assoc]
  simpa only [Fθ, Dθ, heq] using hi

theorem hasDerivAt_coefficient {G D : ℝ → Plane → Plane}
    (hG : Continuous G.uncurry) (hD : Continuous D.uncurry)
    (hd : ∀ t z, HasDerivAt (fun s => G s z) (D t z) t)
    {R : ℝ} (hR : 0 < R) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => coefficient R n (G s)) (coefficient R n (D t)) t := by
  have hh := ((hasDerivAt_kernel_integral hG hD hd hR n t).const_mul
    ((2 * Real.pi * Complex.I : ℂ)⁻¹)).const_mul ((n + 1 : ℕ) : ℂ)⁻¹
  convert! Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hh using 1

theorem coefficient_bound {G : Plane → Plane} {R M : ℝ} (hR : 0 < R)
    (hM : ∀ z ∈ sphere 0 R, ‖G z‖ ≤ M) (n : ℕ) :
    (n + 1 : ℝ) * ‖coefficient R n G‖ ≤ M / R ^ n := by
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun z => (1 / z ^ (n + 1)) * G z) (c := 0) hR.le (C := M / R ^ (n + 1)) (by
      intro z hz
      have hn : ‖z‖ = R := by simpa only [mem_sphere_iff_norm, sub_zero] using hz
      simp only [norm_mul, norm_div, norm_one, norm_pow, hn]
      simpa only [div_eq_mul_inv, mul_comm, mul_one] using
        mul_le_mul_of_nonneg_left (hM z hz) (by positivity : 0 ≤ (R ^ (n + 1))⁻¹))
  calc
    _ = ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ •
        (∮ z in C(0, R), (1 / z ^ (n + 1)) * G z)‖ := by
      simp only [coefficient, norm_star, norm_mul, norm_inv, Complex.norm_natCast, norm_smul]
      push_cast
      field_simp
    _ ≤ R * (M / R ^ (n + 1)) := h
    _ = _ := by rw [pow_succ]; field_simp

theorem coefficient_eq_taylor {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane}
    (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x ∈ S, Euler.PlanarDivCurl.divergenceMap (fderiv ℝ V x) = 0)
    (hcurl : ∀ x ∈ S, Euler.PlanarConvection.curlMap (fderiv ℝ V x) = 0)
    {R : ℝ} (hR : 0 < R) (hball : closedBall 0 R ⊆ S) (n : ℕ) :
    coefficient R n (fun z => star (fderiv ℝ V z 1)) =
      ExteriorTaylorCoefficients.coefficient V 0 (n + 1) := by
  have hd := ExteriorComplexAnalytic.differentiableOn_conjugate hS hV hdiv hcurl
  have hC := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hR n
    ((hd.deriv hS).mono hball)
  have heq : (∮ z in C(0, R), (1 / z ^ (n + 1)) * star (fderiv ℝ V z 1)) =
      ∮ z in C(0, R), (1 / (z - 0) ^ (n + 1)) • deriv (fun z => star (V z)) z := by
    apply circleIntegral.integral_congr hR.le
    intro z hz
    change (1 / z ^ (n + 1)) * star (fderiv ℝ V z 1) =
      (1 / (z - 0) ^ (n + 1)) • deriv (fun z => star (V z)) z
    have hzS := hball (sphere_subset_closedBall hz)
    have hv := ((hV z hzS).differentiableAt (hS.mem_nhds hzS)).hasFDerivAt
    rw [(ExteriorComplexAnalytic.hasDerivAt_conjugate hv (hdiv z hzS) (hcurl z hzS)).deriv]
    simp only [sub_zero, smul_eq_mul]
  rw [coefficient, heq, hC, ← iteratedDeriv_succ']
  have hn : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have halg (z : ℂ) : (((n + 1 : ℕ) : ℂ)⁻¹ *
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ * ((2 * Real.pi * Complex.I / n.factorial) • z))) =
        z / ((n + 1).factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    simp only [smul_eq_mul]
    field_simp
  rw [halg]
  simp [ExteriorTaylorCoefficients.coefficient]

theorem coefficient_derivative_sum {G D : ℝ → Plane → Plane}
    (hG : Continuous G.uncurry) (hD : Continuous D.uncurry)
    (hd : ∀ t z, HasDerivAt (fun s => G s z) (D t z) t)
    {R M : ℝ} (hR : 4 ≤ R) (t : ℝ) (hM : ∀ z ∈ sphere 0 R, ‖D t z‖ ≤ M) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (n + 1) *
      ‖deriv (fun s => coefficient R n (G s)) t‖) ∧
      (∑' n : ℕ, (2 : ℝ) ^ (n + 1) *
        ‖deriv (fun s => coefficient R n (G s)) t‖) ≤ 4 * M := by
  have hRpos : 0 < R := by linarith
  have hMn : 0 ≤ M := by
    have h := coefficient_bound hRpos hM 0
    simp only [Nat.cast_zero, zero_add, one_mul, pow_zero, div_one] at h
    exact (norm_nonneg _).trans h
  have hdrop (n : ℕ) : ‖coefficient R n (D t)‖ ≤ M / R ^ n := by
    apply (le_mul_of_one_le_left (norm_nonneg _) ?_).trans (coefficient_bound hRpos hM n)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hpoint (n : ℕ) : (2 : ℝ) ^ (n + 1) *
      ‖deriv (fun s => coefficient R n (G s)) t‖ ≤ (2 * M) * (1 / 2 : ℝ) ^ n := by
    rw [(hasDerivAt_coefficient hG hD hd hRpos n t).deriv]
    calc
      _ ≤ (2 : ℝ) ^ (n + 1) * (M / R ^ n) := mul_le_mul_of_nonneg_left (hdrop n) (by positivity)
      _ = (2 * M) * (2 / R) ^ n := by simp only [div_pow, pow_succ]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) (by positivity)
        exact (div_le_iff₀ hRpos).mpr (by linarith)
  have hgeo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs := (hgeo.mul_left (2 * M)).of_nonneg_of_le (fun n => by positivity) hpoint
  refine ⟨hs, (Summable.tsum_le_tsum hpoint hs (hgeo.mul_left _)).trans_eq ?_⟩
  rw [hgeo.tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num
  ring

theorem hasDerivAt_taylor_coefficient {S : Set Plane} (hS : IsOpen S)
    {V D : ℝ → Plane → Plane}
    (hV : ∀ s, DifferentiableOn ℝ (V s) S)
    (hdiv : ∀ s x, x ∈ S → Euler.PlanarDivCurl.divergenceMap (fderiv ℝ (V s) x) = 0)
    (hcurl : ∀ s x, x ∈ S → Euler.PlanarConvection.curlMap (fderiv ℝ (V s) x) = 0)
    (hG : Continuous (fun p : ℝ × Plane => star (fderiv ℝ (V p.1) p.2 1)))
    (hD : Continuous D.uncurry)
    (hjet : ∀ s z, HasDerivAt (fun τ => star (fderiv ℝ (V τ) z 1)) (D s z) s)
    {R : ℝ} (hR : 0 < R) (hball : closedBall 0 R ⊆ S) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => ExteriorTaylorCoefficients.coefficient (V s) 0 (n + 1))
      (coefficient R n (D t)) t := by
  have heq : (fun s => ExteriorTaylorCoefficients.coefficient (V s) 0 (n + 1)) =
      fun s => coefficient R n (fun z => star (fderiv ℝ (V s) z 1)) := by
    funext s
    exact (coefficient_eq_taylor hS (hV s) (hdiv s) (hcurl s) hR hball n).symm
  rw [heq]
  exact hasDerivAt_coefficient (G := fun s z => star (fderiv ℝ (V s) z 1)) hG hD hjet hR n t

theorem taylor_coefficient_derivative_sum {S : Set Plane} (hS : IsOpen S)
    {V D : ℝ → Plane → Plane}
    (hV : ∀ s, DifferentiableOn ℝ (V s) S)
    (hdiv : ∀ s x, x ∈ S → Euler.PlanarDivCurl.divergenceMap (fderiv ℝ (V s) x) = 0)
    (hcurl : ∀ s x, x ∈ S → Euler.PlanarConvection.curlMap (fderiv ℝ (V s) x) = 0)
    (hG : Continuous (fun p : ℝ × Plane => star (fderiv ℝ (V p.1) p.2 1)))
    (hD : Continuous D.uncurry)
    (hjet : ∀ s z, HasDerivAt (fun τ => star (fderiv ℝ (V τ) z 1)) (D s z) s)
    {R M : ℝ} (hR : 4 ≤ R) (hball : closedBall 0 R ⊆ S) (t : ℝ)
    (hM : ∀ z ∈ sphere 0 R, ‖D t z‖ ≤ M) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (n + 1) *
      ‖deriv (fun s => ExteriorTaylorCoefficients.coefficient (V s) 0 (n + 1)) t‖) ∧
      (∑' n : ℕ, (2 : ℝ) ^ (n + 1) *
        ‖deriv (fun s => ExteriorTaylorCoefficients.coefficient (V s) 0 (n + 1)) t‖) ≤ 4 * M := by
  have heq : ∀ n : ℕ, (fun s => ExteriorTaylorCoefficients.coefficient (V s) 0 (n + 1)) =
      fun s => coefficient R n (fun z => star (fderiv ℝ (V s) z 1)) := by
    intro n
    funext s
    exact (coefficient_eq_taylor hS (hV s) (hdiv s) (hcurl s) (by linarith) hball n).symm
  simp_rw [heq]
  exact coefficient_derivative_sum (G := fun s z => star (fderiv ℝ (V s) z 1)) hG hD hjet hR t hM

theorem coefficient_derivative_sum_eta_four {G D : ℝ → Plane → Plane}
    (hG : Continuous G.uncurry) (hD : Continuous D.uncurry)
    (hd : ∀ t z, HasDerivAt (fun s => G s z) (D t z) t)
    {R η B : ℝ} (hR : 4 ≤ R) (t : ℝ)
    (hB : ∀ z ∈ sphere 0 R, ‖D t z‖ ≤ η ^ 4 * B) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (n + 1) *
      ‖deriv (fun s => coefficient R n (G s)) t‖) ∧
      (∑' n : ℕ, (2 : ℝ) ^ (n + 1) *
        ‖deriv (fun s => coefficient R n (G s)) t‖) ≤ 4 * η ^ 4 * B := by
  obtain ⟨hs, hb⟩ := coefficient_derivative_sum hG hD hd hR t hB
  refine ⟨hs, hb.trans_eq ?_⟩
  ring

/-- Actual core scaling supplies the extra eta^4, before the circle estimate.
The continuity hypotheses concern the literal field and material first jet.
Their local-domain/actual-centroid specialization is deliberately separate. -/
theorem core_coefficient_derivative_sum (η : ℝ) (V : ℝ → Plane → Plane) (b : ℝ → Plane)
    (b' : ℝ → Plane)
    (L : ℝ → Plane → (ℝ × Plane) →L[ℝ] (Plane →L[ℝ] Plane))
    (hb : ∀ s, HasDerivAt b (b' s) (η ^ 2 * s))
    (hJ : ∀ s z, HasFDerivAt (MaterialStreamHessian.spatialJacobian (Function.uncurry V))
      (L s z) (ExteriorCoreScaling.point η b s z))
    (hG : Continuous (fun p : ℝ × Plane =>
      star (fderiv ℝ (ExteriorCoreScaling.velocity η V b p.1) p.2 1)))
    (hD : Continuous (fun p : ℝ × Plane =>
      star ((η ^ 4 • L p.1 p.2 (1, b' p.1)) (1 : Plane))))
    {R B : ℝ} (hR : 4 ≤ R) (t : ℝ)
    (hB : ∀ z ∈ sphere 0 R, ‖L t z (1, b' t)‖ ≤ B) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (n + 1) * ‖deriv (fun s => coefficient R n
      (fun z => star (fderiv ℝ (ExteriorCoreScaling.velocity η V b s) z 1))) t‖) ∧
      (∑' n : ℕ, (2 : ℝ) ^ (n + 1) * ‖deriv (fun s => coefficient R n
        (fun z => star (fderiv ℝ (ExteriorCoreScaling.velocity η V b s) z 1))) t‖) ≤ 4 * η ^ 4 * B := by
  let G : ℝ → Plane → Plane := fun s z =>
    star (fderiv ℝ (ExteriorCoreScaling.velocity η V b s) z 1)
  let D : ℝ → Plane → Plane := fun s z => star ((η ^ 4 • L s z (1, b' s)) (1 : Plane))
  have hd (s : ℝ) (z : Plane) : HasDerivAt (fun τ => G τ z) (D s z) s := by
    have hh := (ExteriorCoreScaling.hasDerivAt_fderiv_velocity η V b s z (b' s)
      (hJ s z) (hb s)).clm_apply (hasDerivAt_const s (1 : Plane))
    convert! Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hh using 1
    simp [D]
  apply coefficient_derivative_sum_eta_four (G := G) (D := D) hG hD hd hR t
  intro z hz
  change ‖star ((η ^ 4 • L t z (1, b' t)) (1 : Plane))‖ ≤ η ^ 4 * B
  rw [norm_star, _root_.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ((L t z (1, b' t)).le_opNorm (1 : Plane)).trans (by simpa using hB z hz)

end EulerLean.Patch.ExteriorCoefficientTime
