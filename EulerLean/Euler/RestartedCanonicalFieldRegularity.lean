import EulerLean.Euler.RestartedCanonicalScaling
import EulerLean.Euler.SpatialLpScaling
import EulerLean.Euler.IntervalCanonicalFieldRegularity

/-!
# Actual normalized canonical-path regularity after restart

Source: normalization (3.11). The same original vorticity is sampled at
t0+(d²/Gamma)s and normalized by d²/Gamma in space. Actual original Lp
classes pull back through the genuine continuous time map, then the
proved spatial norm-of-differences identity transfers continuity.
Original finite L1/L-infinity bounds give a finite normalized bound.

All membership, class continuity, joint canonical continuity, speed and
Osgood conclusions below are DERIVED from original physical data. Their
finite qualitative constants may depend on d, Gamma and the actual norm
bound; they are not quantitative concentration constants. The interval
may have length zero. No momentum equation or flow-existence claim is made.
-/

noncomputable section
namespace EulerLean.Euler.RestartedCanonicalFieldRegularity

open Set Filter MeasureTheory
open scoped ENNReal Topology

def timeMap {d Γ T t₀ S : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) (ht₀ : 0 ≤ t₀)
    (hEnd : t₀ + CanonicalSpatialFlowScaling.slope d Γ * S ≤ T)
    (s : Icc (0 : ℝ) S) : Icc (0 : ℝ) T :=
  ⟨t₀ + CanonicalSpatialFlowScaling.slope d Γ * s,
    RestartedCanonicalScaling.time_mem hd hΓ ht₀ hEnd s.property⟩

theorem continuous_timeMap {d Γ T t₀ S : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) (ht₀ : 0 ≤ t₀)
    (hEnd : t₀ + CanonicalSpatialFlowScaling.slope d Γ * S ≤ T) :
    Continuous (timeMap hd hΓ ht₀ hEnd) := by
  unfold timeMap
  fun_prop

theorem memLp_vorticity_at {d Γ T t₀ S : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) (ht₀ : 0 ≤ t₀)
    (hEnd : t₀ + CanonicalSpatialFlowScaling.slope d Γ * S ≤ T)
    {ω : ℝ → Plane → ℝ} {p : ℝ≥0∞}
    (hω : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) p volume)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) S) :
    MemLp (RestartedCanonicalScaling.vorticity d Γ t₀ ω s) p volume :=
  SpatialLpScaling.memLp_density hd Γ
    (hω _ (RestartedCanonicalScaling.time_mem hd hΓ ht₀ hEnd hs))

theorem continuous_toLp_vorticity {d Γ T t₀ S : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    (ht₀ : 0 ≤ t₀) (hEnd : t₀ + CanonicalSpatialFlowScaling.slope d Γ * S ≤ T)
    {ω : ℝ → Plane → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hω : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) p volume)
    (hc : by
      let : Fact (1 ≤ p) := ⟨hp⟩
      exact Continuous (fun t : Icc (0 : ℝ) T => (hω t t.property).toLp (ω t))) :
    by
      let : Fact (1 ≤ p) := ⟨hp⟩
      exact Continuous (fun s : Icc (0 : ℝ) S =>
        (memLp_vorticity_at hd hΓ ht₀ hEnd hω s.property).toLp
          (RestartedCanonicalScaling.vorticity d Γ t₀ ω s)) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let τ := timeMap hd hΓ ht₀ hEnd
  have hpull : Continuous (fun s : Icc (0 : ℝ) S => (hω (τ s) (τ s).property).toLp (ω (τ s))) :=
    hc.comp (continuous_timeMap hd hΓ ht₀ hEnd)
  exact SpatialLpScaling.continuous_toLp_density hd hΓ hp
    (fun s : Icc (0 : ℝ) S => hω (τ s) (τ s).property) hpull

/-- Finite actual original norms supply a finite normalized norm sum.
Time zero of the new interval is a genuine physical time, so M>=0 is
derived rather than assumed, including when S=0. -/
theorem uniform_norm_bound {d Γ T t₀ S : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    (ht₀ : 0 ≤ t₀) (hS : 0 ≤ S)
    (hEnd : t₀ + CanonicalSpatialFlowScaling.slope d Γ * S ≤ T)
    {ω : ℝ → Plane → ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 1 volume)
    (hTop : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) ⊤ volume)
    (hM : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
      (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M) :
    ∃ M' ≥ 0, ∀ s ∈ Icc (0 : ℝ) S,
      (eLpNorm (RestartedCanonicalScaling.vorticity d Γ t₀ ω s) 1 volume).toReal +
        (eLpNorm (RestartedCanonicalScaling.vorticity d Γ t₀ ω s) ⊤ volume).toReal ≤ M' := by
  obtain ⟨M, hM⟩ := hM
  have ht₀T := RestartedCanonicalScaling.time_mem hd hΓ ht₀ hEnd (s := 0) ⟨le_rfl, hS⟩
  simp only [mul_zero, add_zero] at ht₀T
  have hM0 : 0 ≤ M := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans (hM t₀ ht₀T)
  refine ⟨(Γ⁻¹ + d ^ 2 / Γ) * M, by positivity, ?_⟩
  intro s hs
  have hst := RestartedCanonicalScaling.time_mem hd hΓ ht₀ hEnd hs
  have hN1 := (SpatialLpScaling.finite_real_norm hd hΓ (h1 _ hst)).2
  have hNT := (SpatialLpScaling.finite_real_norm hd hΓ (hTop _ hst)).2
  rw [SpatialLpScaling.normFactor_one hd Γ] at hN1
  rw [SpatialLpScaling.normFactor_top] at hNT
  change (eLpNorm (CanonicalSpatialRescaling.density d Γ (ω (t₀ + CanonicalSpatialFlowScaling.slope d Γ * s)))
      1 volume).toReal + (eLpNorm (CanonicalSpatialRescaling.density d Γ
        (ω (t₀ + CanonicalSpatialFlowScaling.slope d Γ * s))) ⊤ volume).toReal ≤ _
  rw [hN1, hNT]
  have hOne : (eLpNorm (ω (t₀ + CanonicalSpatialFlowScaling.slope d Γ * s)) 1 volume).toReal ≤ M := by
    linarith only [hM _ hst, ENNReal.toReal_nonneg (a := eLpNorm (ω (t₀ + CanonicalSpatialFlowScaling.slope d Γ * s)) ⊤ volume)]
  have hInfinity : (eLpNorm (ω (t₀ + CanonicalSpatialFlowScaling.slope d Γ * s)) ⊤ volume).toReal ≤ M := by
    linarith only [hM _ hst, ENNReal.toReal_nonneg (a := eLpNorm (ω (t₀ + CanonicalSpatialFlowScaling.slope d Γ * s)) 1 volume)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hOne (inv_nonneg.mpr hΓ.le))
    (mul_le_mul_of_nonneg_left hInfinity (div_nonneg (sq_nonneg d) hΓ.le))).trans_eq (by ring)

/-- All normalized path certificates are conclusions about the SAME
actual vorticity, with no normalized continuity or norm-bound input. -/
theorem path_properties {d Γ T t₀ S : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    (ht₀ : 0 ≤ t₀) (hS : 0 ≤ S)
    (hEnd : t₀ + CanonicalSpatialFlowScaling.slope d Γ * S ≤ T)
    {ω : ℝ → Plane → ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 1 volume)
    (h3 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 3 volume)
    (hc1 : Continuous (fun t : Icc (0 : ℝ) T => (h1 t t.property).toLp (ω t)))
    (hc3 : by
      let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
      exact Continuous (fun t : Icc (0 : ℝ) T => (h3 t t.property).toLp (ω t)))
    (hTop : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) ⊤ volume)
    (hM : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
      (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M) :
    let ν := RestartedCanonicalScaling.vorticity d Γ t₀ ω
    ∃ hN1 : ∀ s ∈ Icc (0 : ℝ) S, MemLp (ν s) 1 volume,
      ∃ hN3 : ∀ s ∈ Icc (0 : ℝ) S, MemLp (ν s) 3 volume,
      ∃ _hNTop : ∀ s ∈ Icc (0 : ℝ) S, MemLp (ν s) ⊤ volume,
        Continuous (fun s : Icc (0 : ℝ) S => (hN1 s s.property).toLp (ν s)) ∧
        (by
          let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
          exact Continuous (fun s : Icc (0 : ℝ) S => (hN3 s s.property).toLp (ν s))) ∧
        ∃ M' ≥ 0, ∀ s ∈ Icc (0 : ℝ) S,
          (eLpNorm (ν s) 1 volume).toReal + (eLpNorm (ν s) ⊤ volume).toReal ≤ M' := by
  refine ⟨fun _ hs => memLp_vorticity_at hd hΓ ht₀ hEnd h1 hs,
    fun _ hs => memLp_vorticity_at hd hΓ ht₀ hEnd h3 hs,
    fun _ hs => memLp_vorticity_at hd hΓ ht₀ hEnd hTop hs, ?_, ?_, ?_⟩
  · exact continuous_toLp_vorticity hd hΓ ht₀ hEnd le_rfl h1 hc1
  · exact continuous_toLp_vorticity hd hΓ ht₀ hEnd (by norm_num) h3 hc3
  · exact uniform_norm_bound hd hΓ ht₀ hS hEnd h1 hTop hM

theorem source_field_inputs {d Γ T t₀ S : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    (ht₀ : 0 ≤ t₀) (hS : 0 ≤ S)
    (hEnd : t₀ + CanonicalSpatialFlowScaling.slope d Γ * S ≤ T)
    {ω : ℝ → Plane → ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 1 volume)
    (h3 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 3 volume)
    (hc1 : Continuous (fun t : Icc (0 : ℝ) T => (h1 t t.property).toLp (ω t)))
    (hc3 : by
      let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
      exact Continuous (fun t : Icc (0 : ℝ) T => (h3 t t.property).toLp (ω t)))
    (hTop : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) ⊤ volume)
    (hM : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
      (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M) :
    let ν := RestartedCanonicalScaling.vorticity d Γ t₀ ω
    ContinuousOn (fun p : ℝ × Plane => canonicalVelocity (ν p.1) p.2) (Icc (0 : ℝ) S ×ˢ univ) ∧
      ∃ U ≥ 0, ∃ Ao > 0, ∃ Co ≥ 0, 1 + 2 * U * S = Ao ∧
        (∀ s ∈ Icc (0 : ℝ) S, ∀ x, ‖canonicalVelocity (ν s) x‖ ≤ U) ∧
        ∀ s ∈ Icc (0 : ℝ) S, ∀ x y, ‖x - y‖ ≤ Ao →
          ‖canonicalVelocity (ν s) x - canonicalVelocity (ν s) y‖ ≤
            Co * Osgood.osgoodModulus Ao ‖x - y‖ := by
  obtain ⟨hN1, hN3, hNTop, hNc1, hNc3, M', _, hNM⟩ :=
    path_properties hd hΓ ht₀ hS hEnd h1 h3 hc1 hc3 hTop hM
  exact IntervalCanonicalFieldRegularity.source_field_inputs hS hN1 hN3 hNc1 hNc3 hNTop hNM

end EulerLean.Euler.RestartedCanonicalFieldRegularity
