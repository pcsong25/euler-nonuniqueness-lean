import EulerLean.Vortex.Outgoing
import EulerLean.Vortex.SaddleCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The actual outgoing phase primitive

Source: Lemma 2.3, (2.16), PDF p.16. The quotient defining P′ is replaced
by an explicitly equal smooth expression before dividing by U. The actual
complex ODE and the fixed-phase chart imply the phase invariant. Offset
errors in the remaining clauses of Lemma 2.3 are separate obligations.
-/

noncomputable section

namespace EulerLean.Vortex.PhasePrimitive

open Set Filter MeasureTheory Intrinsic
open scoped Topology Interval

def radius (u : ℝ) : ℝ := inverseRadius 1 (u / 2)

def phaseDrift (r : ℝ) : ℝ := (r - 1) * (r ^ 2 + 1) / r ^ 3

def branchU (r : ℝ) : ℝ := 2 * (r - 1) / Real.sqrt r

def branchRate (r : ℝ) : ℝ :=
  (r + 1) * Real.sqrt (1 + r ^ 2) * Real.sqrt (2 * r - 1) / r ^ 3

/-- The smooth quotient, with no removable denominator U. -/
def radialIntegrand (r : ℝ) : ℝ :=
  Real.sqrt (1 + r ^ 2) * Real.sqrt r / (2 * (r + 1) * Real.sqrt (2 * r - 1))

def integrand (u : ℝ) : ℝ := radialIntegrand (radius u)

def P (u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, integrand v

theorem contDiff_radius : ContDiff ℝ (⊤ : ℕ∞) radius :=
  contDiff_inverseRadius.comp (contDiff_const.prodMk (contDiff_id.div_const 2))

theorem radius_gt_half {u : ℝ} (hu : -1 < u) : 1 / 2 < radius u := by
  have hq := inverseRadiusRatio_pos (u / 2)
  have hquad := inverseRadiusRatio_quadratic (u / 2)
  have hprod := mul_pos (show 0 < u + 1 by linarith) hq
  unfold radius inverseRadius
  rw [one_mul]
  by_contra h
  have hsq : inverseRadiusRatio (u / 2) ^ 2 ≤ 1 / 2 := le_of_not_gt h
  have hq1 : inverseRadiusRatio (u / 2) < 1 := by nlinarith
  nlinarith

theorem contDiffAt_radialIntegrand {r : ℝ} (hr : 1 / 2 < r) :
    ContDiffAt ℝ (⊤ : ℕ∞) radialIntegrand r := by
  have hr0 : 0 < r := by linarith
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.sqrt (1 + x ^ 2)) r :=
    (contDiffAt_const.add (contDiffAt_id.pow 2)).sqrt
    (show 1 + r ^ 2 ≠ 0 by positivity)
  have hroot : ContDiffAt ℝ (⊤ : ℕ∞) Real.sqrt r := contDiffAt_id.sqrt hr0.ne'
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.sqrt (2 * x - 1)) r :=
    ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).sqrt
    (show 2 * r - 1 ≠ 0 by linarith)
  exact (hs.mul hroot).div
    ((contDiffAt_const.mul (contDiffAt_id.add contDiffAt_const)).mul hc)
    (ne_of_gt (mul_pos (mul_pos (by norm_num) (by linarith))
      (Real.sqrt_pos.mpr (by linarith))))

theorem contDiffAt_integrand {u : ℝ} (hu : -1 < u) :
    ContDiffAt ℝ (⊤ : ℕ∞) integrand u :=
  (contDiffAt_radialIntegrand (radius_gt_half hu)).comp u contDiff_radius.contDiffAt

theorem contDiffOn_integrand : ContDiffOn ℝ (⊤ : ℕ∞) integrand (Ioi (-1 : ℝ)) :=
  fun _ hu => (contDiffAt_integrand hu).contDiffWithinAt

theorem hasDerivAt_P {u : ℝ} (hu : -1 < u) : HasDerivAt P (integrand u) u := by
  have hc := contDiffOn_integrand.continuousOn
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (ordConnected_Ioi.uIcc_subset (by norm_num : (0 : ℝ) ∈ Ioi (-1)) hu)).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi u hu)
    ((hc u hu).continuousAt (isOpen_Ioi.mem_nhds hu))

theorem contDiffOn_P : ContDiffOn ℝ (⊤ : ℕ∞) P (Ioi (-1 : ℝ)) := by
  apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mpr
  refine ⟨fun u hu => (hasDerivAt_P hu).differentiableAt.differentiableWithinAt, ?_⟩
  exact contDiffOn_integrand.congr (fun u hu => (hasDerivAt_P hu).deriv)

theorem P_zero : P 0 = 0 := intervalIntegral.integral_same

theorem radius_zero : radius 0 = 1 := by
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [radius, inverseRadius, inverseRadiusRatio, hs]

theorem integrand_zero : integrand 0 = 1 / lambda := by
  rw [integrand, radius_zero]
  norm_num [radialIntegrand, lambda]
  have hroot : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The smooth extension has the exact reciprocal reference saddle rate. -/
theorem hasDerivAt_P_zero : HasDerivAt P (1 / lambda) 0 := by
  simpa only [integrand_zero] using hasDerivAt_P (u := 0) (by norm_num)

theorem exists_bound_deriv_P_near_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Icc (-(1 : ℝ) / 2) (1 / 2), |deriv P u| ≤ C := by
  have hsub : Icc (-(1 : ℝ) / 2) (1 / 2) ⊆ Ioi (-1 : ℝ) := by
    intro u hu
    change -1 < u
    linarith [hu.1]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (contDiffOn_integrand.continuousOn.mono hsub)
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro u hu
  rw [(hasDerivAt_P (hsub hu)).deriv]
  exact (hC u hu).trans (le_max_left _ _)

theorem branchRate_pos {r : ℝ} (hr : 1 / 2 < r) : 0 < branchRate r := by
  have hr0 : 0 < r := by linarith
  unfold branchRate
  exact div_pos (mul_pos (mul_pos (by linarith)
    (Real.sqrt_pos.mpr (by positivity))) (Real.sqrt_pos.mpr (by linarith)))
    (pow_pos hr0 3)

/-- Cancellation is proved without division by U, so the equality remains valid at R=1. -/
theorem radialIntegrand_mul_branchRate_branchU {r : ℝ} (hr : 1 / 2 < r) :
    radialIntegrand r * (branchRate r * branchU r) = phaseDrift r := by
  have hr0 : 0 < r := by linarith
  have hroot := (Real.sqrt_pos.mpr hr0).ne'
  have hcross := (Real.sqrt_pos.mpr (show 0 < 2 * r - 1 by linarith)).ne'
  have hplus : r + 1 ≠ 0 := by linarith
  unfold radialIntegrand branchRate branchU phaseDrift
  generalize hceq : Real.sqrt (2 * r - 1) = c at hcross ⊢
  field_simp [hroot, hcross, hplus, hr0.ne']
  rw [Real.sq_sqrt (show 0 ≤ 1 + r ^ 2 by positivity)]
  ring

theorem radialIntegrand_eq_source_quotient {r : ℝ} (hr : 1 < r) :
    radialIntegrand r = phaseDrift r / (branchRate r * branchU r) := by
  have hRate := branchRate_pos (show 1 / 2 < r by linarith)
  have hU : 0 < branchU r := div_pos (mul_pos (by norm_num) (by linarith))
    (Real.sqrt_pos.mpr (by linarith))
  exact (eq_div_iff (mul_pos hRate hU).ne').mpr
    (radialIntegrand_mul_branchRate_branchU (by linarith))

theorem radius_actualU {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A z w = 1) (hV : ActualSaddle.V z w = 0) :
    radius (ActualSaddle.U z w) = R z w := by
  have hX : ActualSaddle.U z w / 2 = shapeX 1 (R z w) := by
    rw [Outgoing.U_eq hz hw hA hV, shapeX, one_mul]
    ring
  rw [radius, hX, LocalChart.inverseRadius_shapeX 1 (R z w) (by norm_num) (R_pos hz hw)]

theorem actual_rate_eq_branchRate {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A z w = 1) (hV : ActualSaddle.V z w = 0) (hC : 0 < C z w) :
    ActualSaddle.rate z w = branchRate (R z w) := by
  rw [ActualSaddle.rate, hA, Outgoing.S_eq_sqrt hA, Outgoing.C_eq_sqrt hz hw hA hV hC,
    Outgoing.Delta_eq_two_mul_R hz hw hA hV]
  unfold branchRate
  have hR := (R_pos hz hw).ne'
  field_simp

/-- The fixed-phase chart's actual angular velocity is −1+g*, with the source signs. -/
theorem mean_velocity_add_one {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A z w = 1) (hV : ActualSaddle.V z w = 0) :
    (-A z w / R z w ^ 2 - 2 * A z w * B z w ^ 2 /
      (R z w ^ 2 * Delta z w)) + 1 = phaseDrift (R z w) := by
  rw [hA, Outgoing.B_eq_R_sub_one hz hw hA hV, Outgoing.Delta_eq_two_mul_R hz hw hA hV]
  unfold phaseDrift
  have hR := (R_pos hz hw).ne'
  field_simp
  ring

theorem integrand_mul_actual_rate_U {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A z w = 1) (hV : ActualSaddle.V z w = 0) (hC : 0 < C z w)
    (hU : 0 < ActualSaddle.U z w) :
    integrand (ActualSaddle.U z w) * (ActualSaddle.rate z w * ActualSaddle.U z w) =
      phaseDrift (R z w) := by
  rw [integrand, radius_actualU hz hw hA hV, actual_rate_eq_branchRate hz hw hA hV hC,
    Outgoing.U_eq hz hw hA hV]
  exact radialIntegrand_mul_branchRate_branchU
    (by linarith [Outgoing.one_lt_R hz hw hA hV hU])

/-- The smooth extension agrees with the literal source integrand at every positive
branch state, using the actual coordinate-only saddle coefficient. -/
theorem integrand_eq_coordinate_quotient (θ₀ : ℝ) (z w : Plane)
    (hq : (((z, w), (0 : Plane))) ∈ LocalChart.physicalDomain θ₀)
    (hA : A z w = 1) (hV : ActualSaddle.V z w = 0) (hU : 0 < ActualSaddle.U z w) :
    integrand (ActualSaddle.U z w) = phaseDrift (R z w) /
      (coordinateRate (1, ActualSaddle.U z w, 0) * ActualSaddle.U z w) := by
  obtain ⟨hz, hw⟩ := LocalChart.physical_nonzero θ₀ _ hq
  have hrate := actual_rate_eq_coordinateRate θ₀ _ hq
  rw [hA, hV] at hrate
  have hR : 1 / 2 < R z w := by linarith [Outgoing.one_lt_R hz hw hA hV hU]
  have ha : 0 < coordinateRate (1, ActualSaddle.U z w, 0) := by
    rw [← hrate, actual_rate_eq_branchRate hz hw hA hV hq.2.1]
    exact branchRate_pos hR
  apply (eq_div_iff (mul_pos ha hU).ne').mpr
  rw [← hrate]
  exact integrand_mul_actual_rate_U hz hw hA hV hq.2.1 hU

/-- The actual complex vortex ODE proves the phase invariant in the actual fixed-phase
chart; neither angular nor scalar reduced equations are assumed as separate oracles. -/
theorem hasDerivAt_phaseInvariant {z w : ℝ → Plane} {t θ₀ : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hq : (((z t, w t), (0 : Plane))) ∈ LocalChart.physicalDomain θ₀)
    (hA : A (z t) (w t) = 1) (hV : ActualSaddle.V (z t) (w t) = 0)
    (hU : 0 < ActualSaddle.U (z t) (w t)) :
    HasDerivAt (fun s => ForwardChart.meanAngle θ₀ (z s) (w s) + s -
      P (ActualSaddle.U (z s) (w s))) 0 t := by
  obtain ⟨hz0, hw0⟩ := LocalChart.physical_nonzero θ₀ _ hq
  have hm : z t - w t ≠ 0 := by
    intro h
    have ha : A (z t) (w t) = 0 := by rw [A, sub_eq_zero.mp h, sub_self]
    linarith
  have hp : z t + w t ≠ 0 := by
    intro h
    have ha : A (z t) (w t) = 0 := by
      rw [A, eq_neg_of_add_eq_zero_left h, Complex.normSq_neg, sub_self]
    linarith
  have hu := ActualSaddle.hasDerivAt_U hz hw hz0 hw0 hm hp hq.1
  have hP := (hasDerivAt_P (by linarith : -1 < ActualSaddle.U (z t) (w t))).comp t hu
  have hθ := ForwardChart.hasDerivAt_meanAngle hz hw hq
  have h := (hθ.add (hasDerivAt_id t)).sub hP
  apply h.congr_deriv
  rw [integrand_mul_actual_rate_U hz0 hw0 hA hV hq.2.1 hU]
  linarith [mean_velocity_add_one hz0 hw0 hA hV]

/-- The literal source quotient, whose value at zero does not encode its smooth extension. -/
def sourceIntegrand (u : ℝ) : ℝ :=
  phaseDrift (radius u) / (coordinateRate (1, u, 0) * u)

def sourceP (u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, sourceIntegrand v

/-- Every positive scalar U is realized by the genuine inverse chart; consequently
the smooth integrand equals the source quotient for every U>0, not just along a given orbit. -/
theorem integrand_eq_sourceIntegrand {u : ℝ} (hu : 0 < u) : integrand u = sourceIntegrand u := by
  have hroot := inverseRadiusRatio_pos (u / 2)
  have hquad := inverseRadiusRatio_quadratic (u / 2)
  have hless : u / 2 < inverseRadiusRatio (u / 2) := by
    by_contra h
    have hm := mul_nonpos_of_nonneg_of_nonpos hroot.le
      (sub_nonpos.mpr (le_of_not_gt h))
    nlinarith
  have harg : |((0 : ℝ) - u) / 2| < inverseRadiusRatio ((u + 0) / 2) := by
    rw [show ((0 : ℝ) - u) / 2 = -(u / 2) by ring, abs_neg,
      abs_of_pos (show 0 < u / 2 by linarith), add_zero]
    exact hless
  let p : FullChartSmooth.Parameters := ((1, u, 0), (0, 0))
  have hφ : (inverseSaddleShape p.1).2.2 ∈ Ioo (0 : ℝ) Real.pi :=
    inverseAngle_mem_Ioo _ _ harg
  have hp : p ∈ LocalChart.parameterDomain 0 :=
    ⟨⟨⟨by norm_num [p], harg⟩, mem_univ _⟩,
      ForwardChart.source_phase_offsets 0 0 _ (by norm_num; positivity) hφ⟩
  let q := FullChartSmooth.inverseTuple p
  have hq : q ∈ LocalChart.physicalDomain 0 := LocalChart.inverseTuple_mem_physicalDomain 0 p hp
  have hforward := LocalChart.forward_inverseTuple_of_parameterDomain 0 p hp
  have hA : A q.1.1 q.1.2 = 1 := congrArg (fun r : FullChartSmooth.Parameters => r.1.1) hforward
  have hU : ActualSaddle.U q.1.1 q.1.2 = u :=
    congrArg (fun r : FullChartSmooth.Parameters => r.1.2.1) hforward
  have hV : ActualSaddle.V q.1.1 q.1.2 = 0 :=
    congrArg (fun r : FullChartSmooth.Parameters => r.1.2.2) hforward
  obtain ⟨hz, hw⟩ := LocalChart.physical_nonzero 0 q hq
  have hR := radius_actualU hz hw hA hV
  have h := integrand_eq_coordinate_quotient 0 q.1.1 q.1.2 hq hA hV (by rwa [hU])
  rw [hU] at hR h
  rw [← hR] at h
  exact h

/-- Changing the removable value at the integral's lower endpoint does not change P. -/
theorem P_eq_sourceP {u : ℝ} (hu : 0 ≤ u) : P u = sourceP u := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [] with v
  intro hv
  rw [uIoc_of_le hu] at hv
  exact integrand_eq_sourceIntegrand hv.1

end EulerLean.Vortex.PhasePrimitive
