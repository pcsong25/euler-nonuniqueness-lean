import EulerLean.Vortex.ReceiverIntegral

/-!
# The actual exponentially weighted receiver-forcing tail

Source: the proof of Proposition 2.4, PDF p.20. A genuine primitive and
absolute integrability compute the linear exponential majorant. The actual
forcing growth then gives one tail constant before all phases and scales.
-/

noncomputable section

namespace EulerLean.Vortex.ReceiverCoefficient

open Set MeasureTheory Filter Intrinsic
open scoped Topology

def linearTailPrimitive (r s : ℝ) : ℝ :=
  -Real.exp (-lambda * s) * ((s + r) / lambda + 1 / lambda ^ 2)

theorem hasDerivAt_linearTailPrimitive (r s : ℝ) :
    HasDerivAt (linearTailPrimitive r) (Real.exp (-lambda * s) * (s + r)) s := by
  have he := ((hasDerivAt_id s).const_mul (-lambda)).exp
  have hl := (((hasDerivAt_id s).add_const r).div_const lambda).add_const (1 / lambda ^ 2)
  have hd := (he.mul hl).neg
  convert! hd using 1
  · funext x
    simp [linearTailPrimitive]
  · simp only [id_eq, mul_one]
    field_simp [lambda_pos.ne']
    ring

theorem linearTailPrimitive_tendsto_zero (r : ℝ) :
    Tendsto (linearTailPrimitive r) atTop (𝓝 0) := by
  have ht : Tendsto (fun s : ℝ => s * Real.exp (-lambda * s)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 lambda lambda_pos
  have he : Tendsto (fun s : ℝ => Real.exp (-lambda * s)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 lambda lambda_pos
  have h := ((ht.const_mul lambda⁻¹).add
    (he.const_mul (r / lambda + 1 / lambda ^ 2))).neg
  simp only [mul_zero, add_zero, neg_zero] at h
  apply h.congr'
  filter_upwards [] with s
  simp only [linearTailPrimitive, div_eq_mul_inv]
  ring

/-- Absolute integrability precedes the improper FTC computation. -/
theorem weighted_linear_integrable (r : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (-lambda * s) * (s + r)) (Ioi 0) := by
  have ht : IntegrableOn (fun s : ℝ => s * Real.exp (-lambda * s)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 1) (p := 1) (b := lambda) (by norm_num) (by norm_num) lambda_pos
  have he : IntegrableOn (fun s : ℝ => Real.exp (-lambda * s)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith [lambda_pos] : -lambda < 0) 0
  apply (ht.add (he.const_mul r)).congr
  filter_upwards [] with s
  simp only [Pi.add_apply]
  ring

theorem integral_weighted_linear_tail (r S : ℝ) (hS : 0 ≤ S) :
    (∫ s in Ioi S, Real.exp (-lambda * s) * (s + r)) =
      Real.exp (-lambda * S) * ((S + r) / lambda + 1 / lambda ^ 2) := by
  have hint := (weighted_linear_integrable r).mono_set (Ioi_subset_Ioi hS)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s _ => hasDerivAt_linearTailPrimitive r s) hint (linearTailPrimitive_tendsto_zero r)
  simpa only [linearTailPrimitive, zero_sub, neg_mul, neg_neg] using h

theorem integral_weighted_linear_tail_le (r S : ℝ) (hr : 0 ≤ r) (hS : 0 ≤ S) :
    (∫ s in Ioi S, Real.exp (-lambda * s) * (s + r)) ≤
      (1 + S + r) * Real.exp (-lambda * S) := by
  have hlambda : 1 ≤ lambda := by
    unfold lambda
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h₁ : (S + r) / lambda ≤ S + r :=
    (div_le_iff₀ lambda_pos).mpr (by nlinarith)
  have h₂ : (1 : ℝ) / lambda ^ 2 ≤ 1 :=
    (div_le_iff₀ (sq_pos_of_pos lambda_pos)).mpr (by nlinarith [sq_nonneg (lambda - 1)])
  rw [integral_weighted_linear_tail r S hS]
  calc
    _ ≤ Real.exp (-lambda * S) * (1 + S + r) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = _ := mul_comm _ _

/-- A proved linear-growth bound controls a genuinely integrable forcing tail. -/
theorem weighted_tail_of_growth {f : ℝ → ℝ} {r G S : ℝ}
    (hf : IntegrableOn (fun s => Real.exp (-lambda * s) * f s) (Ioi 0))
    (hG : 0 ≤ G) (hr : 0 ≤ r) (hS : 0 ≤ S)
    (hgrowth : ∀ s ∈ Ici 0, |f s| ≤ G * (s + r)) :
    IntegrableOn (fun s => Real.exp (-lambda * s) * f s) (Ioi S) ∧
      |∫ s in Ioi S, Real.exp (-lambda * s) * f s| ≤
        G * (1 + S + r) * Real.exp (-lambda * S) := by
  refine ⟨hf.mono_set (Ioi_subset_Ioi hS), ?_⟩
  have hmajor := ((weighted_linear_integrable r).mono_set (Ioi_subset_Ioi hS)).const_mul G
  change ‖∫ s in Ioi S, Real.exp (-lambda * s) * f s‖ ≤ _
  calc
    _ ≤ ∫ s in Ioi S, G * (Real.exp (-lambda * s) * (s + r)) := by
      apply norm_integral_le_of_norm_le hmajor
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (hgrowth s (hS.trans (show S < s from hs).le))
        (Real.exp_pos _).le).trans_eq (by ring)
    _ = G * ∫ s in Ioi S, Real.exp (-lambda * s) * (s + r) := integral_const_mul _ _
    _ ≤ G * ((1 + S + r) * Real.exp (-lambda * S)) :=
      mul_le_mul_of_nonneg_left (integral_weighted_linear_tail_le r S hr hS) hG
    _ = _ := by ring

/-- One fixed constant bounds all actual forcing tails. No tail estimate is
assumed: growth and absolute integrability both come from the actual orbit. -/
theorem actual_forcing_tail {u : ℝ → VortexState} {a K : ℝ}
    (ha : a < 0) (hK : 16 ≤ K)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ collisionFree)
    (hA₀ : A (u 0).1 (u 0).2 = 1) (hV₀ : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC₀ : 0 < C (u 0).1 (u 0).2)
    (hR₀ : R (u 0).1 (u 0).2 = 8 * K ^ 2)
    (hdir : OutgoingAsymptotics.outDirection u = 1) :
    ∃ G > 0, ∀ ψ r : ℝ, 0 < r → ∀ S ≥ 0,
      IntegrableOn (fun s => Real.exp (-lambda * s) * actualForcing u r ψ s) (Ioi S) ∧
      |∫ s in Ioi S, Real.exp (-lambda * s) * actualForcing u r ψ s| ≤
        G * (1 + S + r) * Real.exp (-lambda * S) := by
  let A₀ : ℝ := 24 * (Real.sqrt 2 + 1)
  let B₀ : ℝ := 36 * (4 * ‖OutgoingAsymptotics.midpointLimit u‖ + 4224 / K)
  let G : ℝ := max A₀ B₀
  have hG : 0 < G := lt_of_lt_of_le (by dsimp only [A₀]; positivity) (le_max_left _ _)
  obtain ⟨_, _, hweighted⟩ := actual_weighted_coefficient ha hK hu hfree hA₀ hV₀ hU₀ hC₀ hR₀ hdir
  refine ⟨G, hG, ?_⟩
  intro ψ r hr S hS
  apply weighted_tail_of_growth (hweighted ψ r hr).1 hG.le hr.le hS
  intro s hs
  have hg := actual_forcing_growth ha hK hu hfree hA₀ hV₀ hU₀ hC₀ hR₀ hdir ψ r hr s hs
  have hAs := mul_le_mul_of_nonneg_right (le_max_left A₀ B₀) hs
  have hBr := mul_le_mul_of_nonneg_right (le_max_right A₀ B₀) hr.le
  calc
    _ ≤ A₀ * s + B₀ * r := hg.trans_eq (by dsimp only [A₀, B₀]; ring)
    _ ≤ G * s + G * r := add_le_add hAs hBr
    _ = _ := by ring

end EulerLean.Vortex.ReceiverCoefficient
