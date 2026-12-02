import EulerLean.Euler.CanonicalRegularFlow
import EulerLean.Euler.CanonicalSpatialFlowScaling

/-!
# Actual prescribed canonical regular flow on any physical interval

The unit-time constructor is applied to the genuine density T*omega(T*s),
whose entire canonical velocity receives the time factor T. The proved
space/time conjugation with d=1 and Gamma=T returns the ORIGINAL field on
the ORIGINAL interval. Measure preservation, the a.e. inverse, common-label
absolute continuity and actual ODE all transfer through that theorem.
No Euler self-consistency or transport of the prescribed density is claimed.
-/

noncomputable section
namespace EulerLean.Euler.IntervalCanonicalRegularFlow

open Set Filter MeasureTheory
open scoped ENNReal Topology

def amplified (T : ℝ) (ω : ℝ → Plane → ℝ) (s : ℝ) : Plane → ℝ := T • ω (T * s)

theorem strongLpPath_amplified {T : ℝ} (hT : 0 < T) {ω : ℝ → Plane → ℝ}
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hω : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) p volume)
    (hc : by
      let : Fact (1 ≤ p) := ⟨hp⟩
      exact Continuous (fun t : Icc (0 : ℝ) T => (hω t t.property).toLp (ω t))) :
    StrongLpPath (amplified T ω) p hp volume := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  have hm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : MemLp (amplified T ω s) p volume := by
    exact (hω (T * s) (Flow.normalizedTime hT ⟨s, hs⟩).property).const_smul T
  refine ⟨hm, ?_⟩
  have hh := (hc.comp (Flow.continuous_normalizedTime hT)).const_smul T
  convert! hh using 1

theorem exists_regularLagrangianFlow {T M : ℝ} (hT : 0 < T) {ω : ℝ → Plane → ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 1 volume)
    (h3 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 3 volume)
    (hc1 : Continuous (fun t : Icc (0 : ℝ) T => (h1 t t.property).toLp (ω t)))
    (hc3 : by
      let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
      exact Continuous (fun t : Icc (0 : ℝ) T => (h3 t t.property).toLp (ω t)))
    (hTop : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) ⊤ volume)
    (hM : ∀ t ∈ Icc (0 : ℝ) T,
      (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M) :
    ∃ X Y : ℝ → Plane → Plane,
      Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (ω t)) X Y := by
  let ν := amplified T ω
  have hν1 : StrongLpPath ν 1 le_rfl volume := strongLpPath_amplified hT le_rfl h1 hc1
  have hν3 : StrongLpPath ν 3 (by norm_num) volume := strongLpPath_amplified hT (by norm_num) h3 hc3
  have hνTop (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : MemLp (ν s) ⊤ volume := by
    exact (hTop (T * s) (Flow.normalizedTime hT ⟨s, hs⟩).property).const_smul T
  have hnorm (p : ℝ≥0∞) (s : ℝ) :
      eLpNorm (ν s) p volume = ENNReal.ofReal T * eLpNorm (ω (T * s)) p volume := by
    simpa only [ν, amplified, Pi.smul_apply, smul_eq_mul, Real.enorm_of_nonneg hT.le] using
      eLpNorm_const_smul T (ω (T * s)) p volume
  have hνM (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (eLpNorm (ν s) 1 volume).toReal + (eLpNorm (ν s) ⊤ volume).toReal ≤ T * M := by
    rw [hnorm, hnorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hT.le,
      ← mul_add]
    exact mul_le_mul_of_nonneg_left (hM _ (Flow.normalizedTime hT ⟨s, hs⟩).property) hT.le
  have hf := (CanonicalRegularFlow.isInvertibleRegularLagrangianFlow hν1 hν3 hνTop hνM).on_unit
  have hr := CanonicalSpatialFlowScaling.regularLagrangianFlow_canonical
    (by norm_num : (0 : ℝ) < 1) hT (by norm_num : (0 : ℝ) ≤ 1) hf hν1.memLp hν3.memLp
  have hendpoint : (1 : ℝ) / CanonicalSpatialFlowScaling.slope 1 T = T := by
    simp [CanonicalSpatialFlowScaling.slope]
  have hdensity : CanonicalSpatialFlowScaling.vorticity 1 T ν = ω := by
    funext s x
    simp only [CanonicalSpatialFlowScaling.vorticity, CanonicalSpatialRescaling.density,
      CanonicalSpatialFlowScaling.slope, one_pow, one_div, one_smul, ν, amplified,
      Pi.smul_apply, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul, inv_mul_cancel_left₀ hT.ne']
  rw [hendpoint, hdensity] at hr
  exact ⟨_, _, hr⟩

end EulerLean.Euler.IntervalCanonicalRegularFlow
