import EulerLean.Euler.RieszLpDuality
import EulerLean.Euler.WeakOneL2StrongLp

/-!
# Genuine finite-q bounds for the actual physical-gradient L2 operator

The strong-p estimate proved by actual weak-(1,1)/L2 interpolation is
applied to the actual self-adjoint double-Riesz maps. Thus no strong-p
bound remains as a hypothesis of the finite-q conclusions. The four real
entries are assembled using the real plane operator norm and genuine
finite Lq norms.

For every real q>=3, ONE fixed positive `largeQConstant` gives the bound
`largeQConstant * q * ||f||q`. The conjugate exponent is q/(q-1), and its
near-one singular factor is exactly q-1. Scalar extraction contributes
1/(2*pi), while assembly of the four physical entries contributes 8*pi.
The low-exponent and q=2 branches also give bounds for every finite q>1.

The arbitrary-input statements concern the already constructed REAL L2
operator on genuine L2 intersection Lq data. Its identification with the
canonical velocity derivative is used only for actual smooth compact
real densities. Rough canonical weak-gradient identification remains a
separate obligation. The normalization is the physical `-2*pi*J*R`,
including its origin contribution, not a principal-value-only operator.
-/

noncomputable section
namespace EulerLean.Euler.RieszLpBounds
open Set Filter MeasureTheory RieszGradientL2
open scoped ENNReal Topology

theorem conjugate_bounds {q : ℝ} (hq : 2 < q) :
    1 < Real.conjExponent q ∧ Real.conjExponent q < 2 := by
  have hd : 0 < q - 1 := by linarith
  unfold Real.conjExponent
  constructor
  · apply (lt_div_iff₀ hd).mpr
    linarith
  · apply (div_lt_iff₀ hd).mpr
    linarith

theorem conjugate_le_three_halves {q : ℝ} (hq : 3 ≤ q) :
    Real.conjExponent q ≤ 3 / 2 := by
  unfold Real.conjExponent
  apply (div_le_iff₀ (by linarith : 0 < q - 1)).mpr
  linarith

theorem conjugate_sub_one {q : ℝ} (hq : 1 < q) :
    Real.conjExponent q - 1 = (q - 1)⁻¹ := by
  unfold Real.conjExponent
  field_simp [(by linarith : q - 1 ≠ 0)]
  ring

theorem riesz_bound {q : ℝ} (hq : 2 < q) (i j : Fin 2) {f : Plane → ℝ}
    (hf2 : MemLp f 2 volume) (hfq : MemLp f (ENNReal.ofReal q) volume) :
    MemLp (riesz i j (hf2.toLp f) : Plane → ℝ) (ENNReal.ofReal q) volume ∧
      (eLpNorm (riesz i j (hf2.toLp f) : Plane → ℝ) (ENNReal.ofReal q) volume).toReal ≤
        ((WeakOneL2StrongLp.interpolationConstant (Real.conjExponent q)) ^
          (1 / Real.conjExponent q) / (2 * Real.pi)) *
            (eLpNorm f (ENNReal.ofReal q) volume).toReal := by
  have hp := conjugate_bounds hq
  exact RieszLpDuality.riesz_transfer
    (Real.HolderConjugate.conjExponent (by linarith : 1 < q)).symm
    (Real.rpow_nonneg (WeakOneL2StrongLp.interpolationConstant_nonneg hp.1 hp.2) _)
    (fun g hg => WeakOneL2StrongLp.norm_bound_class hp.1 hp.2 g hg) i j hf2 hfq

theorem riesz_linear_bound {q : ℝ} (hq : 3 ≤ q) (i j : Fin 2) {f : Plane → ℝ}
    (hf2 : MemLp f 2 volume) (hfq : MemLp f (ENNReal.ofReal q) volume) :
    MemLp (riesz i j (hf2.toLp f) : Plane → ℝ) (ENNReal.ofReal q) volume ∧
      (eLpNorm (riesz i j (hf2.toLp f) : Plane → ℝ) (ENNReal.ofReal q) volume).toReal ≤
        (WeakOneL2StrongLp.nearOneConstant * (q - 1) / (2 * Real.pi)) *
          (eLpNorm f (ENNReal.ofReal q) volume).toReal := by
  have hp := conjugate_bounds (by linarith : 2 < q)
  have hC : 0 ≤ WeakOneL2StrongLp.nearOneConstant := by
    unfold WeakOneL2StrongLp.nearOneConstant
    have h := CalderonZygmundWeakOne.weakConstant_pos
    positivity
  have hh := RieszLpDuality.riesz_transfer
    (Real.HolderConjugate.conjExponent (by linarith : 1 < q)).symm
    (div_nonneg hC (by linarith : 0 ≤ Real.conjExponent q - 1))
    (fun g hg => WeakOneL2StrongLp.near_one_norm_bound_class hp.1
      (conjugate_le_three_halves hq) g hg) i j hf2 hfq
  rw [conjugate_sub_one (by linarith : 1 < q), div_inv_eq_mul] at hh
  exact hh

theorem norm_add_le {r : ℝ≥0∞} (hr : 1 ≤ r) {f g : Plane → ℝ}
    (hf : MemLp f r volume) (hg : MemLp g r volume) :
    (eLpNorm (f + g) r volume).toReal ≤
      (eLpNorm f r volume).toReal + (eLpNorm g r volume).toReal := by
  let : Fact (1 ≤ r) := ⟨hr⟩
  simpa only [← MemLp.toLp_add, Lp.norm_toLp] using
    _root_.norm_add_le (hf.toLp f) (hg.toLp g)

theorem pointwise_operator_bound (f : RealL2) :
    ∀ᵐ x ∂volume, ‖operator f x‖ ≤ (2 * Real.pi) *
      ((‖riesz 0 1 f x‖ + ‖riesz 1 1 f x‖) +
        (‖riesz 0 0 f x‖ + ‖riesz 1 0 f x‖)) := by
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  filter_upwards [coeFn_operator f] with x hx
  rw [hx]
  unfold pointwise
  calc
    _ ≤ ‖(2 * Real.pi) • (rankMap 0 0 (riesz 0 1 f x) + rankMap 1 0 (riesz 1 1 f x))‖ +
        ‖(2 * Real.pi) • (rankMap 0 1 (riesz 0 0 f x) + rankMap 1 1 (riesz 1 0 f x))‖ :=
      norm_sub_le _ _
    _ ≤ (2 * Real.pi) * ‖rankMap 0 0 (riesz 0 1 f x) + rankMap 1 0 (riesz 1 1 f x)‖ +
        (2 * Real.pi) * ‖rankMap 0 1 (riesz 0 0 f x) + rankMap 1 1 (riesz 1 0 f x)‖ := by
      simpa only [Real.norm_of_nonneg hπ] using add_le_add
        (ContinuousLinearMap.opNorm_smul_le (2 * Real.pi) _)
        (ContinuousLinearMap.opNorm_smul_le (2 * Real.pi) _)
    _ ≤ _ := by
      have h1 := _root_.norm_add_le (rankMap 0 0 (riesz 0 1 f x)) (rankMap 1 0 (riesz 1 1 f x))
      have h2 := _root_.norm_add_le (rankMap 0 1 (riesz 0 0 f x)) (rankMap 1 1 (riesz 1 0 f x))
      simp only [norm_rankMap_apply] at h1 h2
      calc
        _ ≤ (2 * Real.pi) * (‖riesz 0 1 f x‖ + ‖riesz 1 1 f x‖) +
            (2 * Real.pi) * (‖riesz 0 0 f x‖ + ‖riesz 1 0 f x‖) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hπ) (mul_le_mul_of_nonneg_left h2 hπ)
        _ = _ := by ring

theorem operator_bound_from_riesz {r : ℝ≥0∞} (hr : 1 ≤ r) (f : RealL2) {A : ℝ}
    (hR : ∀ i j : Fin 2, MemLp (riesz i j f : Plane → ℝ) r volume ∧
      (eLpNorm (riesz i j f : Plane → ℝ) r volume).toReal ≤ A) :
    MemLp (operator f : Plane → Plane →L[ℝ] Plane) r volume ∧
      (eLpNorm (operator f : Plane → Plane →L[ℝ] Plane) r volume).toReal ≤
        (8 * Real.pi) * A := by
  let a : Plane → ℝ := fun x => ‖riesz 0 1 f x‖
  let b : Plane → ℝ := fun x => ‖riesz 1 1 f x‖
  let c : Plane → ℝ := fun x => ‖riesz 0 0 f x‖
  let d : Plane → ℝ := fun x => ‖riesz 1 0 f x‖
  have ha : MemLp a r volume := (hR 0 1).1.norm
  have hb : MemLp b r volume := (hR 1 1).1.norm
  have hc : MemLp c r volume := (hR 0 0).1.norm
  have hd : MemLp d r volume := (hR 1 0).1.norm
  have hsum : MemLp ((a + b) + (c + d)) r volume := (ha.add hb).add (hc.add hd)
  have hsumNorm : (eLpNorm ((a + b) + (c + d)) r volume).toReal ≤ 4 * A := by
    have hab := norm_add_le hr ha hb
    have hcd := norm_add_le hr hc hd
    have habcd := norm_add_le hr (ha.add hb) (hc.add hd)
    have ha' : (eLpNorm a r volume).toReal ≤ A := by
      simpa only [a, eLpNorm_norm] using (hR 0 1).2
    have hb' : (eLpNorm b r volume).toReal ≤ A := by
      simpa only [b, eLpNorm_norm] using (hR 1 1).2
    have hc' : (eLpNorm c r volume).toReal ≤ A := by
      simpa only [c, eLpNorm_norm] using (hR 0 0).2
    have hd' : (eLpNorm d r volume).toReal ≤ A := by
      simpa only [d, eLpNorm_norm] using (hR 1 0).2
    linarith
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  have hmajor : MemLp (fun x => (2 * Real.pi) * (((a + b) + (c + d)) x)) r volume :=
    hsum.const_mul _
  have hbound : ∀ᵐ x ∂volume, ‖operator f x‖ ≤ (2 * Real.pi) * (((a + b) + (c + d)) x) :=
    pointwise_operator_bound f
  have hT : MemLp (operator f : Plane → Plane →L[ℝ] Plane) r volume :=
    hmajor.mono' (Lp.aestronglyMeasurable _) hbound
  refine ⟨hT, ?_⟩
  have he := eLpNorm_mono_ae_real (p := r) hbound
  have hscale : eLpNorm (fun x => (2 * Real.pi) * (((a + b) + (c + d)) x)) r volume =
      ‖2 * Real.pi‖ₑ * eLpNorm ((a + b) + (c + d)) r volume := by
    change eLpNorm ((2 * Real.pi) • ((a + b) + (c + d))) r volume = _
    rw [eLpNorm_const_smul]
  rw [hscale] at he
  have hre := ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top hsum.eLpNorm_ne_top) he
  have hre' : (eLpNorm (operator f : Plane → Plane →L[ℝ] Plane) r volume).toReal ≤
      (2 * Real.pi) * (eLpNorm ((a + b) + (c + d)) r volume).toReal := by
    simpa only [ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hπ] using hre
  calc
    _ ≤ (2 * Real.pi) * (eLpNorm ((a + b) + (c + d)) r volume).toReal := hre'
    _ ≤ (2 * Real.pi) * (4 * A) := mul_le_mul_of_nonneg_left hsumNorm hπ
    _ = _ := by ring

theorem operator_bound {q : ℝ} (hq : 2 < q) {f : Plane → ℝ}
    (hf2 : MemLp f 2 volume) (hfq : MemLp f (ENNReal.ofReal q) volume) :
    MemLp (applyFunction hf2 : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal q) volume ∧
      (eLpNorm (applyFunction hf2 : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal q) volume).toReal ≤
        (4 * (WeakOneL2StrongLp.interpolationConstant (Real.conjExponent q)) ^
          (1 / Real.conjExponent q)) * (eLpNorm f (ENNReal.ofReal q) volume).toReal := by
  have hr : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    exact_mod_cast ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ q)
  have hh := operator_bound_from_riesz hr (hf2.toLp f)
    (fun i j => riesz_bound hq i j hf2 hfq)
  refine ⟨hh.1, hh.2.trans_eq ?_⟩
  field_simp
  ring

def largeQConstant : ℝ := 4 * WeakOneL2StrongLp.nearOneConstant

theorem largeQConstant_pos : 0 < largeQConstant := by
  unfold largeQConstant WeakOneL2StrongLp.nearOneConstant
  have h := CalderonZygmundWeakOne.weakConstant_pos
  positivity

theorem operator_linear_bound {q : ℝ} (hq : 3 ≤ q) {f : Plane → ℝ}
    (hf2 : MemLp f 2 volume) (hfq : MemLp f (ENNReal.ofReal q) volume) :
    MemLp (applyFunction hf2 : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal q) volume ∧
      (eLpNorm (applyFunction hf2 : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal q) volume).toReal ≤
        largeQConstant * q * (eLpNorm f (ENNReal.ofReal q) volume).toReal := by
  have hr : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    exact_mod_cast ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ q)
  have hh := operator_bound_from_riesz hr (hf2.toLp f)
    (fun i j => riesz_linear_bound hq i j hf2 hfq)
  refine ⟨hh.1, hh.2.trans ?_⟩
  calc
    _ = largeQConstant * (q - 1) * (eLpNorm f (ENNReal.ofReal q) volume).toReal := by
      unfold largeQConstant
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : q - 1 ≤ q) largeQConstant_pos.le)
      ENNReal.toReal_nonneg

def finiteConstant (q : ℝ) : ℝ :=
  if q < 2 then WeakOneL2StrongLp.interpolationConstant q ^ (1 / q)
  else if q = 2 then 8 * Real.pi
  else 4 * WeakOneL2StrongLp.interpolationConstant (Real.conjExponent q) ^ (1 / Real.conjExponent q)

theorem finiteConstant_nonneg {q : ℝ} (hq : 1 < q) : 0 ≤ finiteConstant q := by
  unfold finiteConstant
  split_ifs with hq2 hqeq
  · exact Real.rpow_nonneg (WeakOneL2StrongLp.interpolationConstant_nonneg hq hq2) _
  · positivity
  · have hp := conjugate_bounds (lt_of_le_of_ne (le_of_not_gt hq2) (Ne.symm hqeq))
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg
      (WeakOneL2StrongLp.interpolationConstant_nonneg hp.1 hp.2) _)

theorem operator_finite_bound {q : ℝ} (hq : 1 < q) {f : Plane → ℝ}
    (hf2 : MemLp f 2 volume) (hfq : MemLp f (ENNReal.ofReal q) volume) :
    MemLp (applyFunction hf2 : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal q) volume ∧
      (eLpNorm (applyFunction hf2 : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal q) volume).toReal ≤
        finiteConstant q * (eLpNorm f (ENNReal.ofReal q) volume).toReal := by
  by_cases hq2 : q < 2
  · simpa only [finiteConstant, if_pos hq2] using WeakOneL2StrongLp.norm_bound hq hq2 hf2 hfq
  · by_cases hqeq : q = 2
    · subst q
      have hc : finiteConstant 2 = 8 * Real.pi := by norm_num [finiteConstant]
      rw [hc]
      simp only [ENNReal.ofReal_ofNat]
      refine ⟨memLp_applyFunction hf2, ?_⟩
      simpa only [Lp.norm_def] using norm_applyFunction_le hf2
    · have hh := operator_bound (lt_of_le_of_ne (le_of_not_gt hq2) (Ne.symm hqeq)) hf2 hfq
      simpa only [finiteConstant, if_neg hq2, if_neg hqeq] using hh

theorem smooth_gradient_finite_bound {q : ℝ} (hq : 1 < q) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    MemLp (fderiv ℝ (canonicalVelocity ρ)) (ENNReal.ofReal q) volume ∧
      (eLpNorm (fderiv ℝ (canonicalVelocity ρ)) (ENNReal.ofReal q) volume).toReal ≤
        finiteConstant q * (eLpNorm ρ (ENNReal.ofReal q) volume).toReal := by
  have hh := operator_finite_bound hq (hρ.continuous.memLp_of_hasCompactSupport hc : MemLp ρ 2 volume)
    (hρ.continuous.memLp_of_hasCompactSupport hc)
  have he := applyFunction_smooth_ae hρ hc
  refine ⟨hh.1.ae_eq he, ?_⟩
  rw [← eLpNorm_congr_ae he]
  exact hh.2

theorem smooth_gradient_bound {q : ℝ} (hq : 2 < q) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    MemLp (fderiv ℝ (canonicalVelocity ρ)) (ENNReal.ofReal q) volume ∧
      (eLpNorm (fderiv ℝ (canonicalVelocity ρ)) (ENNReal.ofReal q) volume).toReal ≤
        (4 * (WeakOneL2StrongLp.interpolationConstant (Real.conjExponent q)) ^
          (1 / Real.conjExponent q)) * (eLpNorm ρ (ENNReal.ofReal q) volume).toReal := by
  have hh := operator_bound hq (hρ.continuous.memLp_of_hasCompactSupport hc : MemLp ρ 2 volume)
    (hρ.continuous.memLp_of_hasCompactSupport hc)
  have he := applyFunction_smooth_ae hρ hc
  refine ⟨hh.1.ae_eq he, ?_⟩
  rw [← eLpNorm_congr_ae he]
  exact hh.2

theorem smooth_gradient_linear_bound {q : ℝ} (hq : 3 ≤ q) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    MemLp (fderiv ℝ (canonicalVelocity ρ)) (ENNReal.ofReal q) volume ∧
      (eLpNorm (fderiv ℝ (canonicalVelocity ρ)) (ENNReal.ofReal q) volume).toReal ≤
        largeQConstant * q * (eLpNorm ρ (ENNReal.ofReal q) volume).toReal := by
  have hh := operator_linear_bound hq (hρ.continuous.memLp_of_hasCompactSupport hc : MemLp ρ 2 volume)
    (hρ.continuous.memLp_of_hasCompactSupport hc)
  have he := applyFunction_smooth_ae hρ hc
  refine ⟨hh.1.ae_eq he, ?_⟩
  rw [← eLpNorm_congr_ae he]
  exact hh.2

end EulerLean.Euler.RieszLpBounds
