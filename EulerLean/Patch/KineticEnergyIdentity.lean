import EulerLean.Patch.KineticEnergyPairing
import EulerLean.Patch.EnergyBoundary
import EulerLean.Patch.EnergyCutoff

/-!
# Actual neutral kinetic/logarithmic-energy identity

Source: Section7.1, PDFp76. All fields and potentials are literal canonical
integrals. True neutrality supplies global square integrability; actual
compact cutoffs, dominated convergence, and the derived annular boundary
bound justify passage from the genuine C1 tested identity to the plane.
The physical normalization is `(4π)⁻¹ ∫ |u|² = -(1/2) ∫ ωΨ`.
No potential L2 membership or desired boundary/integral limit is assumed.
-/

noncomputable section

namespace EulerLean.Patch.KineticEnergyIdentity

open Set Filter MeasureTheory Euler LogPotentialGradient
open scoped ENNReal Topology

/-- The absolute double-log integrability certificate precedes this
Fubini identification with the actual potential. Neutrality is unnecessary. -/
theorem integrable_vorticity_potential {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → ω x = 0) :
    Integrable (fun x : Plane => ω x * potential ω x) volume := by
  have hi := (LogEnergyIntegrability.integrable_log_interaction h1 hTop hs).integral_prod_left
  have heq (x : Plane) :
      (∫ y : Plane, LogEnergyIntegrability.logKernel (x - y) * ω x * ω y) = ω x * potential ω x := by
    rw [potential, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by ring
  simpa only [heq] using hi

/-- Actual neutral L2 membership follows from L1, the finite L3 norm
derived from boundedness and essential compact support, and zero mass. -/
theorem integrable_kinetic_density {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → ω x = 0)
    (hz : (∫ x : Plane, ω x) = 0) :
    Integrable (fun x : Plane => ‖canonicalVelocity ω x‖ ^ 2) volume :=
  (NeutralCanonicalL2.integral_norm_canonicalVelocity_sq_le
    (by norm_num : (2 : ℝ) < 3) h1
    (EnergyBoundary.memLp_of_ae_compact_support hTop hs _) hz le_rfl hs).1

/-- The actual compact cutoff identity passes to the plane. Neutral
decay supplies the boundary limit; no boundary limit or energy identity
appears among the hypotheses. -/
theorem integral_kinetic_density_eq {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → ω x = 0)
    (hz : (∫ x : Plane, ω x) = 0) :
    (∫ x : Plane, ‖canonicalVelocity ω x‖ ^ 2) =
      -(2 * Real.pi) * ∫ x : Plane, ω x * potential ω x := by
  have hk := integrable_kinetic_density h1 hTop hs hz
  let A := max (2 * max R 0) 1
  let S : ℕ → ℝ := fun n => (n : ℝ) + (1 + A)
  have hSpos (n : ℕ) : 0 < S n := by
    dsimp [S, A]
    linarith [Nat.cast_nonneg (α := ℝ) n, le_max_right (2 * max R 0) 1]
  have hScover (n : ℕ) : 2 * max R 0 ≤ S n := by
    dsimp [S, A]
    linarith [Nat.cast_nonneg (α := ℝ) n, le_max_left (2 * max R 0) 1]
  have hRcover (n : ℕ) : R ≤ S n := by
    linarith [hScover n, le_max_left R 0, le_max_right R 0]
  have hSinf : Tendsto S atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 + A) tendsto_natCast_atTop_atTop
  have hcut (n : ℕ) : ContDiff ℝ 1 (EnergyCutoff.cutoff (S n)) :=
    (EnergyCutoff.contDiff_cutoff _).of_le (by simp)
  have hcutoffLimit (x : Plane) :
      Tendsto (fun n => EnergyCutoff.cutoff (S n) x * ‖canonicalVelocity ω x‖ ^ 2)
        atTop (𝓝 (‖canonicalVelocity ω x‖ ^ 2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hSinf.eventually_ge_atTop ‖x‖] with n hn
    rw [EnergyCutoff.one_of_norm_le (hSpos n) hn, one_mul]
  have hkineticLimit : Tendsto
      (fun n => ∫ x : Plane, EnergyCutoff.cutoff (S n) x * ‖canonicalVelocity ω x‖ ^ 2)
      atTop (𝓝 (∫ x : Plane, ‖canonicalVelocity ω x‖ ^ 2)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖canonicalVelocity ω x‖ ^ 2)
      (fun n => (KineticEnergyPairing.tested_integrability h1 hTop hs (hcut n)
        (EnergyCutoff.hasCompactSupport_cutoff (hSpos n))).1.aestronglyMeasurable) hk
    · intro n
      exact Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_of_nonneg (EnergyCutoff.nonneg _ _),
          Real.norm_of_nonneg (sq_nonneg _)]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (EnergyCutoff.le_one (S n) x) (sq_nonneg ‖canonicalVelocity ω x‖)
    · exact Eventually.of_forall hcutoffLimit
  have hright (n : ℕ) :
      (∫ x : Plane, ω x * EnergyCutoff.cutoff (S n) x * potential ω x) =
        ∫ x : Plane, ω x * potential ω x := by
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    by_cases hx0 : ω x = 0
    · simp only [hx0, zero_mul]
    have hxR : ‖x‖ ≤ R := by
      by_contra hn
      exact hx0 (hx (by simpa only [Metric.mem_closedBall, dist_zero_right] using hn))
    rw [EnergyCutoff.one_of_norm_le (hSpos n) (hxR.trans (hRcover n)), mul_one]
  obtain ⟨C, hC, hgrad⟩ := EnergyCutoff.exists_uniform_gradient_bound
  have hboundary (n : ℕ) := EnergyBoundary.integral_boundary_bound h1 hTop hs hz
    (hSpos n) (hScover n) (hcut n) hC.le (hgrad (S n) (hSpos n))
    (fun x hx => EnergyCutoff.gradient_eq_zero_of_norm_le (hSpos n) hx.le)
    (fun x hx => EnergyCutoff.gradient_eq_zero_of_two_mul_le_norm (hSpos n) hx.le)
  have hinv : Tendsto (fun n => (S n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hSinf
  have hmajor : Tendsto (fun n => 4 * Real.pi * C *
      (2 * max R 0 * (eLpNorm ω 1 volume).toReal) ^ 2 / S n ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, inv_pow, zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
      (hinv.pow 2).const_mul (4 * Real.pi * C * (2 * max R 0 * (eLpNorm ω 1 volume).toReal) ^ 2)
  have hboundaryLimit : Tendsto
      (fun n => ∫ x : Plane, EnergyBoundary.boundary ω (EnergyCutoff.cutoff (S n)) x)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hmajor
    intro n
    simpa only [Real.norm_eq_abs] using (hboundary n).2
  have hidentity (n : ℕ) :
      (∫ x : Plane, EnergyCutoff.cutoff (S n) x * ‖canonicalVelocity ω x‖ ^ 2) +
        (∫ x : Plane, EnergyBoundary.boundary ω (EnergyCutoff.cutoff (S n)) x) =
          -(2 * Real.pi) * ∫ x : Plane, ω x * potential ω x := by
    have ht := (KineticEnergyPairing.cutoff_energy_identity h1 hTop hs (hcut n)
      (EnergyCutoff.hasCompactSupport_cutoff (hSpos n))).2.2.2
    rw [hright n] at ht
    exact ht
  have hconstant : Tendsto
      (fun n => (∫ x : Plane, EnergyCutoff.cutoff (S n) x * ‖canonicalVelocity ω x‖ ^ 2) +
        (∫ x : Plane, EnergyBoundary.boundary ω (EnergyCutoff.cutoff (S n)) x))
      atTop (𝓝 (-(2 * Real.pi) * ∫ x : Plane, ω x * potential ω x)) := by
    simpa only [hidentity] using tendsto_const_nhds
  have hlimit := hkineticLimit.add hboundaryLimit
  rw [add_zero] at hlimit
  exact tendsto_nhds_unique hlimit hconstant

/-- The source's exact normalization, with both genuine integrability
certificates. This conclusion concerns the actual neutral canonical field. -/
theorem source_energy_identity {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → ω x = 0)
    (hz : (∫ x : Plane, ω x) = 0) :
    Integrable (fun x : Plane => ‖canonicalVelocity ω x‖ ^ 2) volume ∧
      Integrable (fun x : Plane => ω x * potential ω x) volume ∧
      (4 * Real.pi)⁻¹ * (∫ x : Plane, ‖canonicalVelocity ω x‖ ^ 2) =
        -(1 / 2 : ℝ) * ∫ x : Plane, ω x * potential ω x := by
  refine ⟨integrable_kinetic_density h1 hTop hs hz, integrable_vorticity_potential h1 hTop hs, ?_⟩
  rw [integral_kinetic_density_eq h1 hTop hs hz]
  field_simp
  ring

end EulerLean.Patch.KineticEnergyIdentity
