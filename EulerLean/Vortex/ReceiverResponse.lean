import EulerLean.Vortex.ReceiverTail
import EulerLean.Vortex.NormalizedSourceOrbit

/-!
# The auxiliary scalar response to the actual moment forcing

Source: the final paragraph of Proposition 2.4, PDF p.20. This is the
globally defined auxiliary scalar equation for the isolated leading-moment
forcing. It does not assert a cascade crossing or extend the spatial Taylor
approximation beyond its source-size regime.
-/

noncomputable section

namespace EulerLean.Vortex.ReceiverResponse

open Set Filter MeasureTheory Intrinsic SignedMoment ReceiverCoefficient
open scoped Topology

/-- The actual absolutely convergent weighted coefficient when the source
orbit has the proved outgoing hypotheses. -/
def coefficient (u : ℝ → VortexState) (r ψ : ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-lambda * t) * actualForcing u r ψ t

/-- The variation-of-constants construction, using the actual moment forcing. -/
def response (u : ℝ → VortexState) (r ψ ε s : ℝ) : ℝ :=
  ε * Real.exp (lambda * s) *
    ∫ t in 0..s, Real.exp (-lambda * t) * actualForcing u r ψ t

theorem response_zero (u : ℝ → VortexState) (r ψ ε : ℝ) : response u r ψ ε 0 = 0 := by
  simp only [response, intervalIntegral.integral_same, mul_zero]

theorem weighted_response (u : ℝ → VortexState) (r ψ ε s : ℝ) :
    Real.exp (-lambda * s) * response u r ψ ε s =
      ε * ∫ t in 0..s, Real.exp (-lambda * t) * actualForcing u r ψ t := by
  have he : Real.exp (-lambda * s) * Real.exp (lambda * s) = 1 := by
    rw [← Real.exp_add, show -lambda * s + lambda * s = 0 by ring, Real.exp_zero]
  calc
    _ = ε * (Real.exp (-lambda * s) * Real.exp (lambda * s)) *
        ∫ t in 0..s, Real.exp (-lambda * t) * actualForcing u r ψ t := by unfold response; ring
    _ = _ := by rw [he, mul_one]

/-- Actual orbit differentiability provides an open continuity domain for
the forcing. This also gives the ordinary derivative of the response at s=0. -/
theorem continuousOn_actualForcing_open {u : ℝ → VortexState} {a r : ℝ}
    (hr : 0 < r) (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t) (ψ : ℝ) :
    ContinuousOn (actualForcing u r ψ) (Ioi (a * r)) := by
  have hut : ContinuousOn (fun s : ℝ => u (s / r)) (Ioi (a * r)) := by
    apply (show ContinuousOn u (Ioi a) from
      fun t ht => (hu t ht).continuousAt.continuousWithinAt).comp
        (continuous_id.div_const r).continuousOn
    intro s hs
    exact (lt_div_iff₀ hr).mpr hs
  have htensor : Continuous (fun z : Plane => tensor z z) :=
    (InnerProductSpace.rankOne ℝ).continuous.clm_apply continuous_id
  have hy (i : Fin 4) : ContinuousOn (fun s => rotation (Circle.exp ψ)
      (ConfigurationField.centralState (u (s / r)).1 (u (s / r)).2 i)) (Ioi (a * r)) := by
    fin_cases i
    · simpa [ConfigurationField.centralState, CenteredGeometry.points, Function.comp_def] using
        (rotation (Circle.exp ψ) : Plane →L[ℝ] Plane).continuous.comp_continuousOn hut.fst
    · simpa [ConfigurationField.centralState, CenteredGeometry.points, Function.comp_def] using
        (rotation (Circle.exp ψ) : Plane →L[ℝ] Plane).continuous.comp_continuousOn hut.fst.neg
    · simpa [ConfigurationField.centralState, CenteredGeometry.points, Function.comp_def] using
        (rotation (Circle.exp ψ) : Plane →L[ℝ] Plane).continuous.comp_continuousOn hut.snd
    · simpa [ConfigurationField.centralState, CenteredGeometry.points, Function.comp_def] using
        (rotation (Circle.exp ψ) : Plane →L[ℝ] Plane).continuous.comp_continuousOn hut.snd.neg
  have hM : ContinuousOn (actualMoment u r ψ) (Ioi (a * r)) := by
    change ContinuousOn (fun s => r • secondMoment (fun i => rotation (Circle.exp ψ)
      (ConfigurationField.centralState (u (s / r)).1 (u (s / r)).2 i))) (Ioi (a * r))
    simp_rw [secondMoment_eq]
    exact ((((htensor.comp_continuousOn (hy 0)).add (htensor.comp_continuousOn (hy 1))).sub
      (htensor.comp_continuousOn (hy 2))).sub (htensor.comp_continuousOn (hy 3))).const_smul r
  have hM₁ : ContinuousOn (fun s => actualMoment u r ψ s 1) (Ioi (a * r)) :=
    hM.clm_apply continuousOn_const
  have hMᵢ : ContinuousOn (fun s => actualMoment u r ψ s Complex.I) (Ioi (a * r)) :=
    hM.clm_apply continuousOn_const
  change ContinuousOn (fun s => projection
    (isometryConjugate (rotation (Circle.exp s)) (ReceiverCoefficient.B (actualMoment u r ψ s))))
      (Ioi (a * r))
  simp_rw [B_eq_antiLinear, isometryConjugate_rotation_antiLinear, projection_antiLinear]
  have hq : Continuous (fun s : ℝ => (Circle.exp s : Plane)) := by
    simp only [Circle.coe_exp]
    fun_prop
  fun_prop

/-- The constructed response solves the actual auxiliary scalar equation,
with a full ordinary derivative at every nonnegative time, including zero. -/
theorem hasDerivAt_response {u : ℝ → VortexState} {a r s : ℝ}
    (ha : a < 0) (hr : 0 < r)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hs : 0 ≤ s) (ψ ε : ℝ) :
    HasDerivAt (response u r ψ ε)
      (lambda * response u r ψ ε s + ε * actualForcing u r ψ s) s := by
  let f : ℝ → ℝ := fun t => Real.exp (-lambda * t) * actualForcing u r ψ t
  have hc : ContinuousOn f (Ioi (a * r)) :=
    (show Continuous (fun t : ℝ => Real.exp (-lambda * t)) by fun_prop).continuousOn.mul
      (continuousOn_actualForcing_open hr hu ψ)
  have hsrc : s ∈ Ioi (a * r) := (mul_neg_of_neg_of_pos ha hr).trans_le hs
  have hsub : uIcc 0 s ⊆ Ioi (a * r) := by
    rw [uIcc_of_le hs]
    intro t ht
    exact (mul_neg_of_neg_of_pos ha hr).trans_le ht.1
  have hi : HasDerivAt (fun b => ∫ t in 0..b, f t) (f s) s :=
    intervalIntegral.integral_hasDerivAt_right
      (hc.mono hsub).intervalIntegrable
      (hc.stronglyMeasurableAtFilter isOpen_Ioi s hsrc)
      ((hc s hsrc).continuousAt (isOpen_Ioi.mem_nhds hsrc))
  have hd := ((((hasDerivAt_id s).const_mul lambda).exp).const_mul ε).mul hi
  apply hd.congr_deriv
  simp only [id_eq, mul_one]
  change ε * (Real.exp (lambda * s) * lambda) * (∫ t in 0..s, f t) +
    (ε * Real.exp (lambda * s)) * f s = _
  have he : Real.exp (lambda * s) * Real.exp (-lambda * s) = 1 := by
    rw [← Real.exp_add, show lambda * s + -lambda * s = 0 by ring, Real.exp_zero]
  calc
    _ = lambda * response u r ψ ε s +
        ε * (Real.exp (lambda * s) * Real.exp (-lambda * s)) * actualForcing u r ψ s := by
      dsimp only [response, f]
      ring
    _ = _ := by rw [he, mul_one]

/-- The weighted limit is an improper-integral limit, not an assumed
asymptotic property of the response. -/
theorem weighted_response_tendsto_of_integrable {u : ℝ → VortexState} {r ψ : ℝ}
    (hf : IntegrableOn (fun s => Real.exp (-lambda * s) * actualForcing u r ψ s) (Ioi 0))
    (ε : ℝ) :
    Tendsto (fun s => Real.exp (-lambda * s) * response u r ψ ε s)
      atTop (𝓝 (ε * coefficient u r ψ)) := by
  have h := (intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id).const_mul ε
  simpa only [weighted_response, coefficient, id_eq] using h

theorem H_zero : SignedCoefficient.H 0 = 2 * Real.sqrt 2 := by
  simp [SignedCoefficient.H]

section ActualOrbit

variable {u : ℝ → VortexState} {a K : ℝ}
  (ha : a < 0) (hK : 16 ≤ K)
  (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
  (hfree : ∀ t ∈ Ioi a, u t ∈ collisionFree)
  (hA : A (u 0).1 (u 0).2 = 1) (hV : ActualSaddle.V (u 0).1 (u 0).2 = 0)
  (hU : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC : 0 < C (u 0).1 (u 0).2)
  (hR : R (u 0).1 (u 0).2 = 8 * K ^ 2) (hdir : OutgoingAsymptotics.outDirection u = 1)

include ha hK hu hfree hA hV hU hC hR hdir

/-- The actual outgoing orbit supplies absolute integrability; the response
therefore has precisely the source's weighted limit. -/
theorem actual_weighted_response_tendsto (ψ r ε : ℝ) (hr : 0 < r) :
    Tendsto (fun s => Real.exp (-lambda * s) * response u r ψ ε s)
      atTop (𝓝 (ε * coefficient u r ψ)) := by
  obtain ⟨_, _, hw⟩ := actual_weighted_coefficient ha hK hu hfree hA hV hU hC hR hdir
  exact weighted_response_tendsto_of_integrable (hw ψ r hr).1 ε

/-- At ψ=0, one small-r threshold and one waiting time work for every
positive response amplitude. The positive weighted component is of order ε.
Both thresholds are fixed before r and ε, from the actual coefficient and
the proved actual forcing tail. -/
theorem actual_response_positive_uniform :
    ∃ r₀ > 0, ∃ S > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      Real.sqrt 2 ≤ coefficient u r 0 ∧
      ∀ ε : ℝ, 0 < ε → ∀ s ≥ S,
        ε * Real.sqrt 2 / 2 ≤ Real.exp (-lambda * s) * response u r 0 ε s ∧
        0 < response u r 0 ε s := by
  obtain ⟨Cw, hCw, hw⟩ := actual_weighted_coefficient ha hK hu hfree hA hV hU hC hR hdir
  obtain ⟨G, hG, htail⟩ := actual_forcing_tail ha hK hu hfree hA hV hU hC hR hdir
  let r₀ : ℝ := Real.sqrt 2 / Cw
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
      G * (1 + s + r₀) * Real.exp (-lambda * s) < Real.sqrt 2 / 2 :=
    hmajor.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < Real.sqrt 2 / 2))
  obtain ⟨S, hS⟩ := eventually_atTop.1 hevent
  have hwait : (0 : ℝ) < max 1 S := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨r₀, hr₀, max 1 S, hwait, ?_⟩
  intro r hr hrr
  have hcr : Cw * r ≤ Real.sqrt 2 := by
    have h := (le_div_iff₀ hCw).mp hrr
    linarith
  have herr : |coefficient u r 0 - 2 * Real.sqrt 2| ≤ Cw * r := by
    simpa only [coefficient, H_zero] using (hw 0 r hr).2
  have hcoefficient : Real.sqrt 2 ≤ coefficient u r 0 := by
    linarith [(abs_le.mp herr).1]
  refine ⟨hcoefficient, ?_⟩
  intro ε hε s hs
  have hs₀ : 0 ≤ s := (hwait.trans_le hs).le
  have hgs : G * (1 + s + r₀) * Real.exp (-lambda * s) < Real.sqrt 2 / 2 :=
    hS s ((le_max_right _ _).trans hs)
  have hgsr : G * (1 + s + r) * Real.exp (-lambda * s) ≤ Real.sqrt 2 / 2 := by
    calc
      _ ≤ G * (1 + s + r₀) * Real.exp (-lambda * s) := by gcongr
      _ ≤ _ := hgs.le
  have htailBound : |∫ t in Ioi s, Real.exp (-lambda * t) * actualForcing u r 0 t| ≤
      Real.sqrt 2 / 2 := ((htail 0 r hr s hs₀).2).trans hgsr
  have hFTC := intervalIntegral.integral_interval_add_Ioi (hw 0 r hr).1
    ((hw 0 r hr).1.mono_set (Ioi_subset_Ioi hs₀))
  change (∫ t in 0..s, Real.exp (-lambda * t) * actualForcing u r 0 t) +
    (∫ t in Ioi s, Real.exp (-lambda * t) * actualForcing u r 0 t) = coefficient u r 0 at hFTC
  have hfinite : Real.sqrt 2 / 2 ≤
      ∫ t in 0..s, Real.exp (-lambda * t) * actualForcing u r 0 t := by
    linarith [(abs_le.mp htailBound).2]
  have hamp : ε * Real.sqrt 2 / 2 ≤ Real.exp (-lambda * s) * response u r 0 ε s := by
    rw [weighted_response]
    calc
      _ = ε * (Real.sqrt 2 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfinite hε.le
  refine ⟨hamp, ?_⟩
  have hweightedpos : 0 < Real.exp (-lambda * s) * response u r 0 ε s :=
    (by positivity : 0 < ε * Real.sqrt 2 / 2).trans_le hamp
  by_contra hn
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-lambda * s)).le
    (le_of_not_gt hn)
  linarith

end ActualOrbit

/-- Construct one genuine normalized source orbit, then its actual auxiliary
responses for every phase, time ratio and amplitude. Positivity uses ψ=0,
one small-r threshold, and one waiting time independent of r and ε. -/
theorem exists_source_response (K : ℝ) (hK : 16 ≤ K) :
    ∃ a < 0, ∃ u : ℝ → VortexState,
      (∀ t ∈ Ioi a, u t ∈ collisionFree ∧ HasDerivAt u (isolatedField (u t)) t) ∧
      A (u 0).1 (u 0).2 = 1 ∧ ActualSaddle.V (u 0).1 (u 0).2 = 0 ∧
      0 < ActualSaddle.U (u 0).1 (u 0).2 ∧ 0 < C (u 0).1 (u 0).2 ∧
      R (u 0).1 (u 0).2 = 8 * K ^ 2 ∧ OutgoingAsymptotics.outDirection u = 1 ∧
      (∀ ψ r ε : ℝ, 0 < r →
        response u r ψ ε 0 = 0 ∧
        (∀ s ≥ 0, HasDerivAt (response u r ψ ε)
          (lambda * response u r ψ ε s + ε * actualForcing u r ψ s) s) ∧
        Tendsto (fun s => Real.exp (-lambda * s) * response u r ψ ε s)
          atTop (𝓝 (ε * coefficient u r ψ))) ∧
      ∃ r₀ > 0, ∃ S > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        Real.sqrt 2 ≤ coefficient u r 0 ∧
        ∀ ε : ℝ, 0 < ε → ∀ s ≥ S,
          ε * Real.sqrt 2 / 2 ≤ Real.exp (-lambda * s) * response u r 0 ε s ∧
          0 < response u r 0 ε s := by
  obtain ⟨a, ha, u, hu, hA, hV, hU, hC, hR, _, hdir⟩ :=
    NormalizedSourceOrbit.exists_normalized_outgoing K hK
  have hode := fun t ht => (hu t ht).2
  have hfree := fun t ht => (hu t ht).1
  refine ⟨a, ha, u, hu, hA, hV, hU, hC, hR, hdir, ?_,
    actual_response_positive_uniform ha hK hode hfree hA hV hU hC hR hdir⟩
  intro ψ r ε hr
  exact ⟨response_zero u r ψ ε, fun s hs => hasDerivAt_response ha hr hode hs ψ ε,
    actual_weighted_response_tendsto ha hK hode hfree hA hV hU hC hR hdir ψ r ε hr⟩

end EulerLean.Vortex.ReceiverResponse
