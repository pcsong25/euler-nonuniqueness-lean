import EulerLean.Scales.ExteriorClockCosts

/-!
# Genuine physical-clock costs from interior-time bounds

Source PDF pp.30--32, (4.4). The actual material derivative and literal B
are controlled only in OPEN interior time. Lebesgue-null endpoints give
AE bounds on the closed measure, without assigning endpoint jets or
replacing the actual coefficient values. Honest scalar ASM and common AE
pointwise bounds prove genuine L1 BEFORE integral monotonicity.

The original proved physical scale identities give the same constant
(CA+CB+CH+CH squared)*h^beta on every physical interval of length at most
one. The existing actual integral substitution then transfers the cost
to s=(t-tin)/tau with the SAME tin and physical interval. No large
normalized duration replaces physical length. No field/norm identity,
source-defect or rotation bound, stopped geometry, PDE or finite-history
construction is asserted by this scalar conversion dependency.
-/

noncomputable section
namespace EulerLean.Scales.ExteriorClockCostsAE
open Set MeasureTheory ExteriorClockCosts

theorem integrated_cost_bound {q L : ℝ} (hq : 3 ≤ q) (hL : 0 ≤ L) (n : ℕ)
    {a b CA CB CH : ℝ} (hab : a ≤ b) (hlen : b-a ≤ 1)
    (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) (hCH : 0 ≤ CH) {A B H : ℝ → ℝ}
    (hAM : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc a b)))
    (hBM : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc a b)))
    (hHM : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc a b)))
    (hNonneg : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc a b)), 0 ≤ A t ∧ 0 ≤ B t ∧ 0 ≤ H t)
    (hBound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc a b)),
      A t ≤ CA*h L^beta q ∧ B t ≤ CB*h L^(2*beta q-1) ∧
      H t ≤ CH*(h L^beta q*R L n^(nu q-3))) :
    IntervalIntegrable (fun t => physicalCost q L n (A t) (B t) (H t)) volume a b ∧
      (∫ t in a..b,physicalCost q L n (A t) (B t) (H t)) ≤
        (CA+CB+CH+CH^2)*h L^beta q := by
  let M := (CA+CB+CH+CH^2)*h L^beta q
  have hM : 0 ≤ M := mul_nonneg (by positivity) (Real.rpow_pos_of_pos (h_pos L) _).le
  have hUpper : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc a b)),
      physicalCost q L n (A t) (B t) (H t) ≤ M := by
    filter_upwards [hNonneg,hBound] with t hn hb
    exact cost_bound hq hL n hCB hCH hn.2.2 hb.1 hb.2.1 hb.2.2
  have hLower : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc a b)),
      0 ≤ physicalCost q L n (A t) (B t) (H t) := by
    filter_upwards [hNonneg] with t hn
    obtain ⟨ha,hb,hh⟩ := hn
    have ht := (tau_pos q L n).le
    have hd := (d_pos q L n).le
    dsimp only [physicalCost]
    positivity
  have hCM : AEStronglyMeasurable (fun t => physicalCost q L n (A t) (B t) (H t))
      ((volume : Measure ℝ).restrict (Icc a b)) :=
    ((hAM.add (hBM.const_mul _)).add (hHM.const_mul _)).add ((hHM.pow 2).const_mul _)
  have hConst : IntegrableOn (fun _ : ℝ => M) (Icc a b) volume :=
    integrableOn_const measure_Icc_lt_top.ne
  have hI : IntegrableOn (fun t => physicalCost q L n (A t) (B t) (H t)) (Icc a b) volume := by
    apply hConst.mono' hCM
    filter_upwards [hUpper,hLower] with t hu hl
    rw [Real.norm_eq_abs,abs_of_nonneg hl]
    exact hu
  have hII := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hI
  have hInt := intervalIntegral.integral_mono_ae_restrict hab hII intervalIntegrable_const hUpper
  rw [intervalIntegral.integral_const,smul_eq_mul] at hInt
  exact ⟨hII,hInt.trans ((mul_le_mul_of_nonneg_right hlen hM).trans_eq (one_mul _))⟩

theorem normalized_integral_bound {q L : ℝ} (hq : 3 ≤ q) (hL : 0 ≤ L) (n : ℕ)
    {tin S CA CB CH : ℝ} (hS : 0 ≤ S) (hlen : tau q L n*S ≤ 1)
    (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) (hCH : 0 ≤ CH) {A B H : ℝ → ℝ}
    (hAM : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc tin (tin+tau q L n*S))))
    (hBM : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc tin (tin+tau q L n*S))))
    (hHM : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc tin (tin+tau q L n*S))))
    (hNonneg : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc tin (tin+tau q L n*S))),
      0 ≤ A t ∧ 0 ≤ B t ∧ 0 ≤ H t)
    (hBound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc tin (tin+tau q L n*S))),
      A t ≤ CA*h L^beta q ∧ B t ≤ CB*h L^(2*beta q-1) ∧
      H t ≤ CH*(h L^beta q*R L n^(nu q-3))) :
    IntervalIntegrable (fun s => normalizedCost q L n
      (A (tin+tau q L n*s)) (B (tin+tau q L n*s)) (H (tin+tau q L n*s))) volume 0 S ∧
      (∫ s in 0..S,normalizedCost q L n
        (A (tin+tau q L n*s)) (B (tin+tau q L n*s)) (H (tin+tau q L n*s))) ≤
        (CA+CB+CH+CH^2)*h L^beta q := by
  have hab : tin ≤ tin+tau q L n*S := le_add_of_nonneg_right (mul_nonneg (tau_pos q L n).le hS)
  have hlen' : tin+tau q L n*S-tin ≤ 1 := by simpa only [add_sub_cancel_left] using hlen
  have hPhysical := integrated_cost_bound hq hL n hab hlen' hCA hCB hCH hAM hBM hHM hNonneg hBound
  have hNormalized := normalized_integral_eq q L n A B H tin S hPhysical.1
  exact ⟨hNormalized.1,hNormalized.2.trans_le hPhysical.2⟩

end EulerLean.Scales.ExteriorClockCostsAE
