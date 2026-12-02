import EulerLean.Vortex.PhasePrimitive
import EulerLean.Vortex.OffsetErrors

/-!
# Lemma 2.3: phase primitive and internal offset errors

Source: Lemma 2.3 and (2.16), supplied PDF pp.16–17, visually checked from
the original PDF. `ξ=χ/d` is the normalized midpoint offset. `P` is the smooth
extension of the literal source integral; the source coordinate order (U,V,A)
is represented by (A,U,V). The phase is the actual fixed-phase local chart.

The offset conclusion concerns genuine full four-label ODE trajectories and
their internal coordinates, with no restriction on the moving mean centroid.
The single error constant is independent of the orientation center. The signed
impulse is conserved; the unweighted mean centroid has a linear velocity bound.
No patch averaging, exterior forcing, or Euler existence is asserted.
-/

noncomputable section

namespace EulerLean.Vortex

open Set MeasureTheory FullChartSmooth

/-- The inverse used in g*(U) really inverts the source's positive branch U(R). -/
theorem phasePrimitive_radius_branchU (r : ℝ) (hr : 1 < r) :
    PhasePrimitive.radius (PhasePrimitive.branchU r) = r := by
  have hx : PhasePrimitive.branchU r / 2 = shapeX 1 r := by
    unfold PhasePrimitive.branchU shapeX
    rw [one_mul]
    ring
  rw [PhasePrimitive.radius, hx, LocalChart.inverseRadius_shapeX 1 r (by norm_num) (by linarith)]

/-- Transparent package of every conclusion of source Lemma 2.3. All hard
clauses are proved below from the actual point-vortex field and fixed chart. -/
def Lemma23Conclusion : Prop :=
  (∀ r : ℝ, 1 < r →
    PhasePrimitive.radius (PhasePrimitive.branchU r) = r ∧
    PhasePrimitive.phaseDrift (PhasePrimitive.radius (PhasePrimitive.branchU r)) =
      (r - 1) * (r ^ 2 + 1) / r ^ 3) ∧
  PhasePrimitive.P 0 = 0 ∧
  (∀ u : ℝ, 0 ≤ u → PhasePrimitive.P u =
    ∫ v in (0 : ℝ)..u,
      PhasePrimitive.phaseDrift (PhasePrimitive.radius v) / (coordinateRate (1, v, 0) * v)) ∧
  ContDiffOn ℝ (⊤ : ℕ∞) PhasePrimitive.P (Ioi (-1 : ℝ)) ∧
  HasDerivAt PhasePrimitive.P (1 / lambda) 0 ∧
  (∃ CP : ℝ, 0 < CP ∧ ∀ u ∈ Icc (-(1 : ℝ) / 2) (1 / 2), |deriv PhasePrimitive.P u| ≤ CP) ∧
  (∀ (z w : ℝ → Plane) (t θ₀ : ℝ),
    HasDerivAt z (positiveVelocity (z t) (w t)) t →
    HasDerivAt w (negativeVelocity (z t) (w t)) t →
    (((z t, w t), (0 : Plane))) ∈ LocalChart.physicalDomain θ₀ →
    Intrinsic.A (z t) (w t) = 1 → ActualSaddle.V (z t) (w t) = 0 →
    0 < ActualSaddle.U (z t) (w t) →
    HasDerivAt (fun s => ForwardChart.meanAngle θ₀ (z s) (w s) + s -
      PhasePrimitive.P (ActualSaddle.U (z s) (w s))) 0 t) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ θ₀ : ℝ, ∀ p : Parameters,
    ∀ y : ℝ → ConfigurationField.Configuration, ∀ t : ℝ,
      p.1 ∈ smallSaddleBox → |p.2.1 - θ₀| ≤ Real.pi / 8 → ‖p.2.2‖ ≤ 1 / 16 →
      HasDerivAt y (ConfigurationField.field (y t)) t →
      CenteredChart.axesCLM (y t) = inverseTuple p →
      ∃ v : Parameters,
        HasDerivAt (fun s => ForwardChart.forward θ₀ (CenteredChart.axesCLM (y s))) v t ∧
        ‖v - OffsetErrors.centralShapeVelocity (inverseTuple p)‖ ≤ C * ‖p.2.2‖ ^ 2 ∧
        HasDerivAt (fun s => ConfigurationField.signedImpulse (y s)) 0 t ∧
        HasDerivAt (fun s => centroid (y s 0) (y s 1) (y s 2) (y s 3))
          (centroid (ConfigurationField.field (y t) 0) (ConfigurationField.field (y t) 1)
            (ConfigurationField.field (y t) 2) (ConfigurationField.field (y t) 3)) t ∧
        ‖centroid (ConfigurationField.field (y t) 0) (ConfigurationField.field (y t) 1)
          (ConfigurationField.field (y t) 2) (ConfigurationField.field (y t) 3)‖ ≤ C * ‖p.2.2‖) ∧
  (∀ (y : ℝ → ConfigurationField.Configuration) (s : Set ℝ) (t₀ : ℝ),
    IsOpen s → IsPreconnected s → t₀ ∈ s →
    (∀ t ∈ s, HasDerivAt y (ConfigurationField.field (y t)) t) →
    ∀ t ∈ s, ConfigurationField.signedImpulse (y t) = ConfigurationField.signedImpulse (y t₀))

/-- The actual isolated point-vortex equations prove the complete source Lemma 2.3. -/
theorem lemma_2_3 : Lemma23Conclusion := by
  refine ⟨?_, PhasePrimitive.P_zero, ?_, PhasePrimitive.contDiffOn_P,
    PhasePrimitive.hasDerivAt_P_zero, PhasePrimitive.exists_bound_deriv_P_near_zero, ?_, ?_, ?_⟩
  · intro r hr
    exact ⟨phasePrimitive_radius_branchU r hr, by
      rw [phasePrimitive_radius_branchU r hr]
      rfl⟩
  · intro u hu
    exact PhasePrimitive.P_eq_sourceP hu
  · intro z w t θ₀ hz hw hq hA hV hU
    exact PhasePrimitive.hasDerivAt_phaseInvariant hz hw hq hA hV hU
  · obtain ⟨C, hCpos, hC⟩ := OffsetErrors.source_box_actual_shape_equations
    refine ⟨max C 8, lt_of_lt_of_le hCpos (le_max_left _ _), ?_⟩
    intro θ₀ p y t hp hθ hξ hy haxes
    obtain ⟨v, hv, herr⟩ := hC θ₀ p y t hp hθ hξ hy haxes
    refine ⟨v, hv, herr.trans ?_, ConfigurationField.hasDerivAt_signedImpulse hy,
      OffsetErrors.hasDerivAt_centroid hy, ?_⟩
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    · exact (OffsetErrors.source_box_centroid_velocity_le_at_state p (y t) hp hξ haxes).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · intro y s t₀ hs hsc ht₀ hy
    exact ConfigurationField.signedImpulse_eq_initial hs hsc ht₀ hy

end EulerLean.Vortex
