import EulerLean.Vortex.ReceiverResponse

/-!
# A fixed positive phase band for the actual auxiliary response

Source: the auxiliary scalar argument in Proposition 2.4, PDF p.20.
The literal coefficient H is positive on one closed interval about zero.
The actual weighted-coefficient and tail estimates then give one scale
threshold and one waiting time for every phase in that interval and every
positive response amplitude. This concerns the isolated leading-moment
response; it does not assert an actual cascade crossing.
-/

noncomputable section

namespace EulerLean.Vortex.ReceiverPositiveBand

open Set Filter MeasureTheory Intrinsic ReceiverCoefficient ReceiverResponse
open scoped Topology

/-- Continuity follows from the literal trigonometric formula for H. -/
theorem continuous_H : Continuous SignedCoefficient.H := by
  unfold SignedCoefficient.H
  fun_prop

/-- A single nonempty closed phase interval has a uniform positive
coefficient. Its radius is independent of the outgoing orbit and scales. -/
theorem exists_closed_phase_band :
    ∃ δ > 0, ∀ ψ ∈ Icc (-δ) δ, 1 ≤ SignedCoefficient.H ψ := by
  have hH₀ : (1 : ℝ) < SignedCoefficient.H 0 := by
    rw [H_zero]
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hevent : ∀ᶠ ψ : ℝ in 𝓝 0, 1 < SignedCoefficient.H ψ :=
    continuous_H.continuousAt.eventually (lt_mem_nhds hH₀)
  obtain ⟨η, hη, hnear⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨η / 2, by positivity, ?_⟩
  intro ψ hψ
  have habs : |ψ| ≤ η / 2 := abs_le.mpr hψ
  have hdist : dist ψ 0 < η := by
    rw [Real.dist_eq, sub_zero]
    linarith
  exact (hnear hdist).le

section ActualOrbit

variable {u : ℝ → VortexState} {a K : ℝ}
  (ha : a < 0) (hK : 16 ≤ K)
  (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
  (hfree : ∀ t ∈ Ioi a, u t ∈ collisionFree)
  (hA : A (u 0).1 (u 0).2 = 1) (hV : ActualSaddle.V (u 0).1 (u 0).2 = 0)
  (hU : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC : 0 < C (u 0).1 (u 0).2)
  (hR : R (u 0).1 (u 0).2 = 8 * K ^ 2) (hdir : OutgoingAsymptotics.outDirection u = 1)

include ha hK hu hfree hA hV hU hC hR hdir

/-- The phase radius, small-scale threshold and waiting time are fixed
before all phases, scales and amplitudes. Both the coefficient and the
finite-time weighted response are bounded below by positive quantities. -/
theorem actual_response_positive_band :
    ∃ δ > 0, ∃ r₀ > 0, ∃ S > 0,
      (∀ ψ ∈ Icc (-δ) δ, 1 ≤ SignedCoefficient.H ψ) ∧
      ∀ ψ ∈ Icc (-δ) δ, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        (1 : ℝ) / 2 ≤ coefficient u r ψ ∧
        ∀ ε : ℝ, 0 < ε → ∀ s ≥ S,
          ε / 4 ≤ Real.exp (-lambda * s) * response u r ψ ε s ∧
          0 < response u r ψ ε s := by
  obtain ⟨δ, hδ, hband⟩ := exists_closed_phase_band
  obtain ⟨Cw, hCw, hw⟩ := actual_weighted_coefficient ha hK hu hfree hA hV hU hC hR hdir
  obtain ⟨G, hG, htail⟩ := actual_forcing_tail ha hK hu hfree hA hV hU hC hR hdir
  let r₀ : ℝ := (1 / 2) / Cw
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  have ht : Tendsto (fun s : ℝ => s * Real.exp (-lambda * s)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 lambda lambda_pos
  have he : Tendsto (fun s : ℝ => Real.exp (-lambda * s)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 lambda lambda_pos
  have hmajor : Tendsto (fun s : ℝ => G * (1 + s + r₀) * Real.exp (-lambda * s))
      atTop (𝓝 0) := by
    have h := ((ht.add (he.const_mul (1 + r₀))).const_mul G)
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [] with s
    ring
  have hevent : ∀ᶠ s : ℝ in atTop,
      G * (1 + s + r₀) * Real.exp (-lambda * s) < (1 : ℝ) / 4 :=
    hmajor.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨S, hS⟩ := eventually_atTop.1 hevent
  have hwait : (0 : ℝ) < max 1 S := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨δ, hδ, r₀, hr₀, max 1 S, hwait, hband, ?_⟩
  intro ψ hψ r hr hrr
  have hcr : Cw * r ≤ (1 : ℝ) / 2 := by
    have h := (le_div_iff₀ hCw).mp hrr
    linarith
  have herr : |coefficient u r ψ - SignedCoefficient.H ψ| ≤ Cw * r :=
    (hw ψ r hr).2
  have hcoefficient : (1 : ℝ) / 2 ≤ coefficient u r ψ := by
    linarith [(abs_le.mp herr).1, hband ψ hψ]
  refine ⟨hcoefficient, ?_⟩
  intro ε hε s hs
  have hs₀ : 0 ≤ s := (hwait.trans_le hs).le
  have hgs : G * (1 + s + r₀) * Real.exp (-lambda * s) < (1 : ℝ) / 4 :=
    hS s ((le_max_right _ _).trans hs)
  have hgsr : G * (1 + s + r) * Real.exp (-lambda * s) ≤ (1 : ℝ) / 4 := by
    calc
      _ ≤ G * (1 + s + r₀) * Real.exp (-lambda * s) := by gcongr
      _ ≤ _ := hgs.le
  have htailBound : |∫ t in Ioi s, Real.exp (-lambda * t) * actualForcing u r ψ t| ≤
      (1 : ℝ) / 4 := ((htail ψ r hr s hs₀).2).trans hgsr
  have hFTC := intervalIntegral.integral_interval_add_Ioi (hw ψ r hr).1
    ((hw ψ r hr).1.mono_set (Ioi_subset_Ioi hs₀))
  change (∫ t in 0..s, Real.exp (-lambda * t) * actualForcing u r ψ t) +
    (∫ t in Ioi s, Real.exp (-lambda * t) * actualForcing u r ψ t) = coefficient u r ψ at hFTC
  have hfinite : (1 : ℝ) / 4 ≤
      ∫ t in 0..s, Real.exp (-lambda * t) * actualForcing u r ψ t := by
    linarith [(abs_le.mp htailBound).2]
  have hamp : ε / 4 ≤ Real.exp (-lambda * s) * response u r ψ ε s := by
    rw [weighted_response]
    calc
      _ = ε * ((1 : ℝ) / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfinite hε.le
  refine ⟨hamp, ?_⟩
  have hweightedpos : 0 < Real.exp (-lambda * s) * response u r ψ ε s :=
    (by positivity : 0 < ε / 4).trans_le hamp
  by_contra hn
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-lambda * s)).le
    (le_of_not_gt hn)
  linarith

end ActualOrbit

/-- Construct one normalized source orbit before fixing the common band,
scale threshold and waiting time for all its auxiliary responses. -/
theorem exists_source_response_positive_band (K : ℝ) (hK : 16 ≤ K) :
    ∃ a < 0, ∃ u : ℝ → VortexState,
      (∀ t ∈ Ioi a, u t ∈ collisionFree ∧ HasDerivAt u (isolatedField (u t)) t) ∧
      A (u 0).1 (u 0).2 = 1 ∧ ActualSaddle.V (u 0).1 (u 0).2 = 0 ∧
      0 < ActualSaddle.U (u 0).1 (u 0).2 ∧ 0 < C (u 0).1 (u 0).2 ∧
      R (u 0).1 (u 0).2 = 8 * K ^ 2 ∧ OutgoingAsymptotics.outDirection u = 1 ∧
      ∃ δ > 0, ∃ r₀ > 0, ∃ S > 0,
        (∀ ψ ∈ Icc (-δ) δ, 1 ≤ SignedCoefficient.H ψ) ∧
        ∀ ψ ∈ Icc (-δ) δ, ∀ r : ℝ, 0 < r → r ≤ r₀ →
          (1 : ℝ) / 2 ≤ coefficient u r ψ ∧
          ∀ ε : ℝ, 0 < ε → ∀ s ≥ S,
            ε / 4 ≤ Real.exp (-lambda * s) * response u r ψ ε s ∧
            0 < response u r ψ ε s := by
  obtain ⟨a, ha, u, hu, hA, hV, hU, hC, hR, _, hdir⟩ :=
    NormalizedSourceOrbit.exists_normalized_outgoing K hK
  exact ⟨a, ha, u, hu, hA, hV, hU, hC, hR, hdir,
    actual_response_positive_band ha hK (fun t ht => (hu t ht).2)
      (fun t ht => (hu t ht).1) hA hV hU hC hR hdir⟩

end EulerLean.Vortex.ReceiverPositiveBand
