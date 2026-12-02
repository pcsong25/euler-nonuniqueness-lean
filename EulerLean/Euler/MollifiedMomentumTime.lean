import EulerLean.Euler.ResidualTensorPairing
import EulerLean.Euler.CanonicalL3Pressure

/-!
# The genuine weak time derivative of spatially mollified momentum

Source: the spatially mollified momentum equation used in Lemma 6.3,
PDF p.65, before the time estimate (6.7). Actual uniform L6 velocity and
L3 pressure bounds give L3 stress rows. Spatial Hölder and genuine product
integrability justify every time/space interchange. The weak Euler equation
then identifies the time derivative of the actual spatial convolution,
without supplying a time derivative or a time modulus as a hypothesis.

The last bound is for an arbitrary fixed compact smooth kernel. The scaled
kernel estimate, weak-time FTC, spatial approximation error and the final
one-half time modulus remain separate obligations.
-/

noncomputable section
namespace EulerLean.Euler.MollifiedMomentumTime

open Set Filter MeasureTheory WeakEquation CompactConvolutionLp
open ResidualTensorPairing BoundedEulerTimeAverages
open scoped ENNReal Topology Convolution

/-- Actual L6/L3 data give the physical quadratic-plus-pressure row in L3. -/
theorem row_memLp_three_and_bound {u : Plane → Plane} {P : Plane → ℝ}
    (hu : MemLp u 6 volume) (hP : MemLp P 3 volume)
    (l : Plane →L[ℝ] ℝ) (hl : ∀ z, ‖l z‖ ≤ ‖z‖)
    (e : Plane) (he : ‖e‖ ≤ 1) :
    MemLp (MomentumStress.row l e u P) 3 volume ∧
      (eLpNorm (MomentumStress.row l e u P) 3 volume).toReal ≤
        (eLpNorm u 6 volume).toReal ^ 2 + (eLpNorm P 3 volume).toReal := by
  have : ENNReal.HolderTriple (6 : ℝ≥0∞) 6 3 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  have hr : MemLp (fun x => l (u x) • u x) 3 volume :=
    hu.smul (hu.continuousLinearMap_comp l)
  have hpv : MemLp (fun x => P x • e) 3 volume :=
    hP.continuousLinearMap_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight e)
  have hnr : eLpNorm (fun x => l (u x) • u x) 3 volume ≤
      eLpNorm (fun x => ‖u x‖ ^ 2) 3 volume := by
    apply eLpNorm_mono_ae_real
    exact Eventually.of_forall fun x => by
      rw [norm_smul, pow_two]
      exact mul_le_mul_of_nonneg_right (hl _) (norm_nonneg _)
  have hrb : (eLpNorm (fun x => l (u x) • u x) 3 volume).toReal ≤
      (eLpNorm u 6 volume).toReal ^ 2 :=
    (ENNReal.toReal_mono (CanonicalL3Pressure.memLp_norm_square_three hu).eLpNorm_ne_top hnr).trans_eq
      (CanonicalL3Pressure.eLpNorm_norm_square_three u)
  have hnp : eLpNorm (fun x => P x • e) 3 volume ≤ eLpNorm P 3 volume :=
    eLpNorm_mono fun x => by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq (mul_one _)
  have hb := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hr.eLpNorm_ne_top, hpv.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hr.aestronglyMeasurable hpv.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 3))
  rw [ENNReal.toReal_add hr.eLpNorm_ne_top hpv.eLpNorm_ne_top] at hb
  exact ⟨hr.add hpv, hb.trans (add_le_add hrb (ENNReal.toReal_mono hP.eLpNorm_ne_top hnp))⟩

/-- Actual integrability of the weighted time convolution, before Fubini. -/
theorem integrable_weighted_convolve {F : ℝ → Plane → Plane}
    (hF : AEStronglyMeasurable (Function.uncurry F) (timeMeasure.prod volume))
    {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C)
    (hs : ∀ᵐ t ∂timeMeasure, MemLp (F t) (ENNReal.ofReal p) volume ∧
      (eLpNorm (F t) (ENNReal.ofReal p) volume).toReal ≤ C)
    {h : ℝ → ℝ} (hh : Integrable h timeMeasure)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (fun t => h t • convolve ρ (F t) x) timeMeasure := by
  have hi := (convolve_average hF hp hC hs hh hρ hc x).1.integral_prod_left
  simpa only [convolve, convolution_eq_swap, ContinuousLinearMap.lsmul_apply, integral_smul] using hi

/-- The actual negative divergence of the spatially smoothed stress. -/
def timeDerivative (ρ : Plane → ℝ) (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ)
    (t : ℝ) (x : Plane) : Plane :=
  -convolve (SmoothedResidual.directionalKernel ρ 1)
      (MomentumStress.row Complex.reCLM 1 (u t) (P t)) x -
    convolve (SmoothedResidual.directionalKernel ρ Complex.I)
      (MomentumStress.row Complex.imCLM Complex.I (u t) (P t)) x

/-- Spatial smoothing has a genuine weak time derivative derived from
the original weak Euler momentum identity. All tested time integrals are
integrable before the displayed equality is asserted. -/
theorem weak_time_identity {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    (hEuler : HasWeakEulerMomentum u P)
    (hu : AEStronglyMeasurable (Function.uncurry u) (timeMeasure.prod volume))
    (hP : AEStronglyMeasurable (Function.uncurry P) (timeMeasure.prod volume))
    {C6 CP : ℝ} (hC6 : 0 ≤ C6) (hCP : 0 ≤ CP)
    (hu6 : ∀ᵐ t ∂timeMeasure, MemLp (u t) 6 volume ∧ (eLpNorm (u t) 6 volume).toReal ≤ C6)
    (hP3 : ∀ᵐ t ∂timeMeasure, MemLp (P t) 3 volume ∧ (eLpNorm (P t) 3 volume).toReal ≤ CP)
    {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhs : tsupport h ⊆ Ioo (0 : ℝ) 1)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (fun t => deriv h t • convolve ρ (u t) x) timeMeasure ∧
      Integrable (fun t => h t • timeDerivative ρ u P t x) timeMeasure ∧
      (∫ t, deriv h t • convolve ρ (u t) x ∂timeMeasure) =
        -(∫ t, h t • timeDerivative ρ u P t x ∂timeMeasure) := by
  let C := C6 ^ 2 + CP
  have hC : 0 ≤ C := add_nonneg (sq_nonneg _) hCP
  have hs (l : Plane →L[ℝ] ℝ) (hl : ∀ z, ‖l z‖ ≤ ‖z‖) (e : Plane) (he : ‖e‖ ≤ 1) :
      ∀ᵐ t ∂timeMeasure, MemLp (MomentumStress.row l e (u t) (P t)) 3 volume ∧
        (eLpNorm (MomentumStress.row l e (u t) (P t)) 3 volume).toReal ≤ C := by
    filter_upwards [hu6, hP3] with t ht hp
    have hr := row_memLp_three_and_bound ht.1 hp.1 l hl e he
    exact ⟨hr.1, hr.2.trans (add_le_add (pow_le_pow_left₀ ENNReal.toReal_nonneg ht.2 2) hp.2)⟩
  have hs1 := hs Complex.reCLM (fun z => Complex.abs_re_le_norm z) 1 (by simp)
  have hsi := hs Complex.imCLM (fun z => Complex.abs_im_le_norm z) Complex.I (by simp)
  have hr1 := MomentumStress.aestronglyMeasurable_row hu hP Complex.reCLM 1
  have hri := MomentumStress.aestronglyMeasurable_row hu hP Complex.imCLM Complex.I
  obtain ⟨hhi, hdhi⟩ := integrable_time_weights hh hhc
  have ha := convolve_average hu (by norm_num : (1 : ℝ) < 6) hC6
    (by simpa only [ENNReal.ofReal_ofNat] using hu6) hdhi hρ hc x
  have hb := convolve_average (F := fun t => MomentumStress.row Complex.reCLM 1 (u t) (P t))
    hr1 (by norm_num : (1 : ℝ) < 3) hC
    (by simpa only [ENNReal.ofReal_ofNat] using hs1) hhi
    (SmoothedResidual.contDiff_directionalKernel hρ 1)
    (SmoothedResidual.hasCompactSupport_directionalKernel hc 1) x
  have hi := convolve_average (F := fun t => MomentumStress.row Complex.imCLM Complex.I (u t) (P t))
    hri (by norm_num : (1 : ℝ) < 3) hC
    (by simpa only [ENNReal.ofReal_ofNat] using hsi) hhi
    (SmoothedResidual.contDiff_directionalKernel hρ Complex.I)
    (SmoothedResidual.hasCompactSupport_directionalKernel hc Complex.I) x
  have hta := integrable_weighted_convolve hu (by norm_num : (1 : ℝ) < 6) hC6
    (by simpa only [ENNReal.ofReal_ofNat] using hu6) hdhi hρ hc x
  have htb := integrable_weighted_convolve (F := fun t => MomentumStress.row Complex.reCLM 1 (u t) (P t))
    hr1 (by norm_num : (1 : ℝ) < 3) hC
    (by simpa only [ENNReal.ofReal_ofNat] using hs1) hhi
    (SmoothedResidual.contDiff_directionalKernel hρ 1)
    (SmoothedResidual.hasCompactSupport_directionalKernel hc 1) x
  have hti := integrable_weighted_convolve (F := fun t => MomentumStress.row Complex.imCLM Complex.I (u t) (P t))
    hri (by norm_num : (1 : ℝ) < 3) hC
    (by simpa only [ENNReal.ofReal_ofNat] using hsi) hhi
    (SmoothedResidual.contDiff_directionalKernel hρ Complex.I)
    (SmoothedResidual.hasCompactSupport_directionalKernel hc Complex.I) x
  have htD : Integrable (fun t => h t • timeDerivative ρ u P t x) timeMeasure := by
    apply (htb.neg.sub hti).congr
    filter_upwards with t
    simp only [Pi.sub_apply, Pi.neg_apply, timeDerivative, smul_sub, smul_neg]
  have hvec := (ha.1.sub hb.1).sub hi.1
  change Integrable (vectorDensity u P h ρ x) (timeMeasure.prod volume) at hvec
  have hzero : (∫ z, vectorDensity u P h ρ x z ∂(timeMeasure.prod volume)) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have hpair (e : Plane) : inner ℝ (∫ z, vectorDensity u P h ρ x z ∂(timeMeasure.prod volume)) e = 0 := by
      rw [real_inner_comm]
      change (innerSL ℝ e) (∫ z, vectorDensity u P h ρ x z ∂(timeMeasure.prod volume)) = 0
      rw [← (innerSL ℝ e).integral_comp_comm hvec]
      have hp : (fun z => (innerSL ℝ e) (vectorDensity u P h ρ x z)) =
          momentumDensity u P (TensorMomentumTests.vectorTest h ρ x e) := by
        funext z
        change inner ℝ e (vectorDensity u P h ρ x z) = _
        rw [real_inner_comm]
        exact inner_vectorDensity u P hh hρ x e z
      rw [hp, ← Flow.spacetimeVolume_eq_restrictedTime_prod]
      exact hEuler.momentum_eq _ (TensorMomentumTests.isInteriorTest_vectorTest hh hhc hhs hρ hc x e)
    exact hpair _
  have heq : (∫ z, vectorDensity u P h ρ x z ∂(timeMeasure.prod volume)) =
      (∫ t, deriv h t • convolve ρ (u t) x ∂timeMeasure) +
        (∫ t, h t • timeDerivative ρ u P t x ∂timeMeasure) := by
    have hsplit : (∫ z, vectorDensity u P h ρ x z ∂(timeMeasure.prod volume)) =
        (∫ z : ℝ × Plane, deriv h z.1 • (ρ (x - z.2) • u z.1 z.2) ∂(timeMeasure.prod volume)) -
        (∫ z : ℝ × Plane, h z.1 • (SmoothedResidual.directionalKernel ρ 1 (x - z.2) •
          MomentumStress.row Complex.reCLM 1 (u z.1) (P z.1) z.2) ∂(timeMeasure.prod volume)) -
        (∫ z : ℝ × Plane, h z.1 • (SmoothedResidual.directionalKernel ρ Complex.I (x - z.2) •
          MomentumStress.row Complex.imCLM Complex.I (u z.1) (P z.1) z.2) ∂(timeMeasure.prod volume)) :=
      (integral_sub (ha.1.sub hb.1) hi.1).trans
        (congrArg (fun a : Plane => a - ∫ z : ℝ × Plane,
          h z.1 • (SmoothedResidual.directionalKernel ρ Complex.I (x - z.2) •
            MomentumStress.row Complex.imCLM Complex.I (u z.1) (P z.1) z.2) ∂(timeMeasure.prod volume))
          (integral_sub ha.1 hb.1))
    rw [hsplit, integral_prod _ ha.1, integral_prod _ hb.1, integral_prod _ hi.1]
    have hconv (k : Plane → ℝ) (F : Plane → Plane) :
        (∫ y, k (x - y) • F y) = convolve k F x := by
      simp only [convolve, convolution_eq_swap, ContinuousLinearMap.lsmul_apply]
    simp_rw [integral_smul, hconv]
    change _ = _ + ∫ t, h t • (-convolve _ _ x - convolve _ _ x) ∂timeMeasure
    simp_rw [smul_sub, smul_neg]
    have hsplitD := integral_sub htb.neg hti
    simp only [Pi.neg_apply] at hsplitD
    rw [hsplitD, integral_neg]
    abel
  exact ⟨hta, htD, eq_neg_iff_add_eq_zero.mpr (heq.symm.trans hzero)⟩

/-- The actual weak time derivative belongs to L3 with the L1 derivative-
kernel coefficient. For the usual rescaled kernel this is precisely the
coefficient that scales as the inverse smoothing radius. -/
theorem memLp_timeDerivative_and_norm_bound {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    {t : ℝ} (hu : MemLp (u t) 6 volume) (hP : MemLp (P t) 3 volume)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    MemLp (timeDerivative ρ u P t) 3 volume ∧
      (eLpNorm (timeDerivative ρ u P t) 3 volume).toReal ≤
        ((eLpNorm (SmoothedResidual.directionalKernel ρ 1) 1 volume).toReal +
          (eLpNorm (SmoothedResidual.directionalKernel ρ Complex.I) 1 volume).toReal) *
        ((eLpNorm (u t) 6 volume).toReal ^ 2 + (eLpNorm (P t) 3 volume).toReal) := by
  have hr1 := row_memLp_three_and_bound hu hP Complex.reCLM (fun z => Complex.abs_re_le_norm z)
    1 (by simp)
  have hri := row_memLp_three_and_bound hu hP Complex.imCLM (fun z => Complex.abs_im_le_norm z)
    Complex.I (by simp)
  have hd1 := SmoothedResidual.contDiff_directionalKernel hρ 1
  have hdi := SmoothedResidual.contDiff_directionalKernel hρ Complex.I
  have hc1 := SmoothedResidual.hasCompactSupport_directionalKernel hc 1
  have hci := SmoothedResidual.hasCompactSupport_directionalKernel hc Complex.I
  have hm1 := memLp_convolve (by norm_num : (1 : ℝ) ≤ 3)
    (by simpa only [ENNReal.ofReal_ofNat] using hr1.1) hd1 hc1
  have hmi := memLp_convolve (by norm_num : (1 : ℝ) ≤ 3)
    (by simpa only [ENNReal.ofReal_ofNat] using hri.1) hdi hci
  have hn1 := norm_convolve_le (by norm_num : (1 : ℝ) ≤ 3)
    (by simpa only [ENNReal.ofReal_ofNat] using hr1.1) hd1 hc1
  have hni := norm_convolve_le (by norm_num : (1 : ℝ) ≤ 3)
    (by simpa only [ENNReal.ofReal_ofNat] using hri.1) hdi hci
  simp only [ENNReal.ofReal_ofNat] at hm1 hmi hn1 hni
  have hsub := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hm1.neg.eLpNorm_ne_top, hmi.eLpNorm_ne_top⟩)
    (eLpNorm_sub_le hm1.neg.aestronglyMeasurable hmi.aestronglyMeasurable
      (by norm_num : (1 : ℝ≥0∞) ≤ 3))
  rw [ENNReal.toReal_add hm1.neg.eLpNorm_ne_top hmi.eLpNorm_ne_top, eLpNorm_neg] at hsub
  have hm : MemLp (timeDerivative ρ u P t) 3 volume := by
    exact (hm1.neg.sub hmi).ae_eq (Eventually.of_forall fun x => rfl)
  refine ⟨hm, ?_⟩
  have heq : timeDerivative ρ u P t =
      -convolve (SmoothedResidual.directionalKernel ρ 1) (MomentumStress.row Complex.reCLM 1 (u t) (P t)) -
        convolve (SmoothedResidual.directionalKernel ρ Complex.I)
          (MomentumStress.row Complex.imCLM Complex.I (u t) (P t)) := by funext x; rfl
  rw [heq]
  exact hsub.trans ((add_le_add
    (hn1.trans (mul_le_mul_of_nonneg_left hr1.2 ENNReal.toReal_nonneg))
    (hni.trans (mul_le_mul_of_nonneg_left hri.2 ENNReal.toReal_nonneg))).trans_eq (by ring))

end EulerLean.Euler.MollifiedMomentumTime
