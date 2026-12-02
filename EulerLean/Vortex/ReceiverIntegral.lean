import EulerLean.Vortex.ReceiverForcing

/-!
# Absolute convergence and weighted coefficient of the actual receiver forcing

Source: Proposition 2.4, (2.21), PDF p.18. Absolute integrability is proved
before estimating the actual improper integral by the leading coefficient H.
-/

noncomputable section

namespace EulerLean.Vortex.ReceiverCoefficient

open Set MeasureTheory SignedMoment Intrinsic

theorem continuousOn_actualForcing {u : ℝ → VortexState} {a r : ℝ}
    (ha : a < 0) (hr : 0 < r)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t) (ψ : ℝ) :
    ContinuousOn (actualForcing u r ψ) (Ici 0) := by
  have hut : ContinuousOn (fun s : ℝ => u (s / r)) (Ici 0) := by
    apply (show ContinuousOn u (Ioi a) from
      fun t ht => (hu t ht).continuousAt.continuousWithinAt).comp
        (continuous_id.div_const r).continuousOn
    intro s hs
    exact ha.trans_le (div_nonneg hs hr.le)
  have htensor : Continuous (fun z : Plane => tensor z z) :=
    (InnerProductSpace.rankOne ℝ).continuous.clm_apply continuous_id
  have hy (i : Fin 4) : ContinuousOn (fun s => rotation (Circle.exp ψ)
      (ConfigurationField.centralState (u (s / r)).1 (u (s / r)).2 i)) (Ici 0) := by
    fin_cases i
    · simpa [ConfigurationField.centralState, CenteredGeometry.points, Function.comp_def] using
        (rotation (Circle.exp ψ) : Plane →L[ℝ] Plane).continuous.comp_continuousOn hut.fst
    · simpa [ConfigurationField.centralState, CenteredGeometry.points, Function.comp_def] using
        (rotation (Circle.exp ψ) : Plane →L[ℝ] Plane).continuous.comp_continuousOn hut.fst.neg
    · simpa [ConfigurationField.centralState, CenteredGeometry.points, Function.comp_def] using
        (rotation (Circle.exp ψ) : Plane →L[ℝ] Plane).continuous.comp_continuousOn hut.snd
    · simpa [ConfigurationField.centralState, CenteredGeometry.points, Function.comp_def] using
        (rotation (Circle.exp ψ) : Plane →L[ℝ] Plane).continuous.comp_continuousOn hut.snd.neg
  have hM : ContinuousOn (actualMoment u r ψ) (Ici 0) := by
    change ContinuousOn (fun s => r • secondMoment (fun i => rotation (Circle.exp ψ)
      (ConfigurationField.centralState (u (s / r)).1 (u (s / r)).2 i))) (Ici 0)
    simp_rw [secondMoment_eq]
    exact ((((htensor.comp_continuousOn (hy 0)).add (htensor.comp_continuousOn (hy 1))).sub
      (htensor.comp_continuousOn (hy 2))).sub (htensor.comp_continuousOn (hy 3))).const_smul r
  have hM₁ : ContinuousOn (fun s => actualMoment u r ψ s 1) (Ici 0) :=
    hM.clm_apply continuousOn_const
  have hMᵢ : ContinuousOn (fun s => actualMoment u r ψ s Complex.I) (Ici 0) :=
    hM.clm_apply continuousOn_const
  change ContinuousOn (fun s => projection
    (isometryConjugate (rotation (Circle.exp s)) (B (actualMoment u r ψ s)))) (Ici 0)
  simp_rw [B_eq_antiLinear, isometryConjugate_rotation_antiLinear,
    projection_antiLinear]
  have hq : Continuous (fun s : ℝ => (Circle.exp s : Plane)) := by
    simp only [Circle.coe_exp]
    fun_prop
  fun_prop

/-- A uniform forcing error has a genuinely absolutely convergent weighted
integral and an error at most E/λ. This analytic dependency is applied below
to the actual orbit, with its continuity and error both proved. -/
theorem weighted_perturbation {f : ℝ → ℝ} {E ψ : ℝ}
    (hf : ContinuousOn f (Ici 0))
    (herr : ∀ s ∈ Ici 0, |f s - SignedCoefficient.leadingForcing ψ s| ≤ E) :
    IntegrableOn (fun s => Real.exp (-lambda * s) * f s) (Ioi 0) ∧
      |(∫ s in Ioi 0, Real.exp (-lambda * s) * f s) - SignedCoefficient.H ψ| ≤ E / lambda := by
  have he : IntegrableOn (fun s : ℝ => Real.exp (-lambda * s)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith [lambda_pos] : -lambda < 0) 0
  have hlead := SignedCoefficient.weighted_leadingForcing_integrable ψ
  have hc : Continuous (fun s : ℝ => SignedCoefficient.leadingForcing ψ s) := by
    unfold SignedCoefficient.leadingForcing
    fun_prop
  have herror : IntegrableOn (fun s => Real.exp (-lambda * s) *
      (f s - SignedCoefficient.leadingForcing ψ s)) (Ioi 0) := by
    apply (he.const_mul E).mono'
    · exact ((show Continuous (fun s : ℝ => Real.exp (-lambda * s)) by fun_prop).continuousOn.mul
        ((hf.sub hc.continuousOn).mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (herr s (show s ∈ Ici (0 : ℝ) from (show 0 < s from hs).le)) (Real.exp_pos _).le).trans_eq (by ring)
  have hfint : IntegrableOn (fun s => Real.exp (-lambda * s) * f s) (Ioi 0) := by
    convert! herror.add hlead using 1
    ext s
    simp only [Pi.add_apply]
    ring
  refine ⟨hfint, ?_⟩
  rw [← SignedCoefficient.weighted_leadingForcing_integral ψ,
    ← integral_sub hfint hlead]
  change ‖∫ s in Ioi 0, Real.exp (-lambda * s) * f s -
    Real.exp (-lambda * s) * SignedCoefficient.leadingForcing ψ s‖ ≤ _
  apply (norm_integral_le_of_norm_le (he.const_mul E) ?_).trans_eq
    (show (∫ s in Ioi 0, E * Real.exp (-lambda * s)) = E / lambda by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith [lambda_pos] : -lambda < 0) 0]
      simp [div_eq_mul_inv])
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (herr s (show s ∈ Ici (0 : ℝ) from (show 0 < s from hs).le)) (Real.exp_pos _).le).trans_eq (by ring)

/-- The actual weighted coefficient differs from the exact source H by O(r).
One positive constant is fixed before all phases and positive scales. -/
theorem actual_weighted_coefficient {u : ℝ → VortexState} {a K : ℝ}
    (ha : a < 0) (hK : 16 ≤ K)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ collisionFree)
    (hA₀ : A (u 0).1 (u 0).2 = 1) (hV₀ : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC₀ : 0 < C (u 0).1 (u 0).2)
    (hR₀ : R (u 0).1 (u 0).2 = 8 * K ^ 2)
    (hdir : OutgoingAsymptotics.outDirection u = 1) :
    ∃ C > 0, ∀ ψ r : ℝ, 0 < r →
      IntegrableOn (fun s => Real.exp (-lambda * s) * actualForcing u r ψ s) (Ioi 0) ∧
      |(∫ s in Ioi 0, Real.exp (-lambda * s) * actualForcing u r ψ s) -
        SignedCoefficient.H ψ| ≤ C * r := by
  have hKpos : 0 < K := by linarith
  have hlambda : 0 < lambda := lambda_pos
  let C₀ : ℝ := 4 * ‖OutgoingAsymptotics.midpointLimit u‖ + 4224 / K
  have hC₀pos : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨36 * C₀ / lambda, by positivity, ?_⟩
  intro ψ r hr
  have herror := actual_forcing_error ha hK hu hfree hA₀ hV₀ hU₀ hC₀ hR₀ hdir ψ r hr
  obtain ⟨hint, hbound⟩ := weighted_perturbation
    (E := 36 * r * C₀) (ψ := ψ)
    (continuousOn_actualForcing ha hr hu ψ) herror
  exact ⟨hint, hbound.trans_eq (by ring)⟩

end EulerLean.Vortex.ReceiverCoefficient
