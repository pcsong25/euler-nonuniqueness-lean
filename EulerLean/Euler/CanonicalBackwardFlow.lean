import EulerLean.Euler.EvolutionCanonicalFlow
import EulerLean.Euler.BoundedEvolutionLpRegularity
import EulerLean.Euler.IntervalFlow

/-!
# Actual canonical backward regular Lagrangian flows

Source PDF65, (6.9). The SAME already constructed canonical two-time maps
supply the elapsed-backward-time map from anchor tau, and their genuine cocycle,
pointwise inverses and proved measure preservation give its actual inverse.
True C1 canonical trajectories and the actual affine clock give the exact
negative drift, before every interval regular-flow obligation is assembled.
No backward ODE, map measurability, measure preservation or flow existence is
assumed as a separate input.

For ANY actual bounded compact-data Lagrangian Euler evolution, exact transport
derives conserved norms and the proved bounded-data regularity derives strong
L3. These discharge every constructor input. The backward endpoint equals the
SAME evolution's original inverse map a.e. at each terminal time by actual
prescribed-field flow identification. No common null set over terminal times
is asserted or required. The backward drift is the actual canonical velocity
representative; arbitrary original velocity representatives are not asserted
pointwise equal to it. General unbounded-vorticity rough-flow existence remains
separate, and no inverse convergence follows from this constructor alone.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalBackwardFlow
open Set Filter MeasureTheory
open scoped ENNReal Topology

def backward (ω : ℝ → Plane → ℝ) (τ s : ℝ) (x : Plane) : Plane :=
  canonicalTwoTimeFlow ω (τ-s) τ x

def inverse (ω : ℝ → Plane → ℝ) (τ s : ℝ) (x : Plane) : Plane :=
  canonicalTwoTimeFlow ω τ (τ-s) x

theorem endpoint (ω : ℝ → Plane → ℝ) (τ : ℝ) :
    backward ω τ τ = CanonicalRegularFlow.inverse ω τ := by
  funext x
  simp only [backward, sub_self, CanonicalRegularFlow.inverse]

section Canonical
variable {ω : ℝ → Plane → ℝ} {M : ℝ}
  (h1 : StrongLpPath ω 1 le_rfl volume)
  (h3 : StrongLpPath ω 3 (by norm_num) volume)
  (hTop : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) ⊤ volume)
  (hM : ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M)
include h1 h3 hTop hM

/-- The actual cocycle and constructed MP maps give a genuine backward RLF,
with the exact minus sign in elapsed time. Its existence is a conclusion. -/
theorem regularFlow {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Flow.IsInvertibleRegularLagrangianFlowOn τ (fun s x ↦ -canonicalVelocity (ω (τ-s)) x)
      (backward ω τ) (inverse ω τ) := by
  have htime (s : ℝ) (hs : s ∈ Icc 0 τ) : τ-s ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hs.1, hs.2, hτ.2]
  have hp := canonicalTwoTimeFlow_properties h1 h3 hTop hM
  refine ⟨?_, ?_, Eventually.of_forall fun x ↦ ?_⟩
  · let clock : Icc (0 : ℝ) τ → Icc (0 : ℝ) 1 := fun s ↦ ⟨τ-s, htime s s.property⟩
    have hc : Continuous clock := (continuous_const.sub continuous_subtype_val).subtype_mk _
    have hm : Measurable (fun p : Icc (0 : ℝ) τ × Plane ↦
        (clock p.1, (⟨τ, hτ⟩ : Icc (0 : ℝ) 1), p.2)) :=
      (hc.measurable.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
    exact (measurable_canonicalTwoTimeFlow h1 h3 hTop hM).comp hm
  · intro s hs
    have ht := htime s hs
    have hi := (hp.2.2 τ hτ (τ-s) ht).2
    exact ⟨CanonicalRegularFlow.measurePreserving_twoTimeFlow h1 h3 hTop hM hτ ht,
      (CanonicalRegularFlow.measurePreserving_twoTimeFlow h1 h3 hTop hM ht hτ).measurable,
      Eventually.of_forall fun x ↦ (hi x).1, Eventually.of_forall fun x ↦ (hi x).2⟩
  · have hc : ContDiff ℝ 1 (fun s ↦ backward ω τ s x) :=
      (hp.1 τ hτ x).1.comp (contDiff_const.sub contDiff_id)
    refine ⟨hc.contDiffOn.absolutelyContinuousOnInterval, ?_, ?_⟩
    · simpa only [backward, sub_zero] using (hp.1 τ hτ x).2.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hd := ((hp.1 τ hτ x).2.2 (τ-s) (htime s (Ioo_subset_Icc_self hs))).1
      simpa only [backward, Function.comp_def, id_eq, neg_one_smul] using
        hd.scomp s ((hasDerivAt_id s).const_sub τ)

end Canonical

/-- Every actual bounded compact-data evolution supplies all canonical path
and norm hypotheses. No backward flow or strong L3 path is an extra input. -/
theorem regularFlow_of_evolution {p : ℝ} {hp : 1 < p} {w₀ : Plane → ℝ}
    (e : LagrangianEulerEvolution p hp w₀) (h1 : MemLp w₀ 1 volume)
    (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Flow.IsInvertibleRegularLagrangianFlowOn τ
      (fun s x ↦ -canonicalVelocity (e.vorticity (τ-s)) x)
      (backward e.vorticity τ) (inverse e.vorticity τ) := by
  have h3 := BoundedEvolutionLpRegularity.strongLp_three e h1 hTop hc
  have hb := EvolutionCanonicalFlow.norm_bounds e h1 hTop
  exact regularFlow e.vorticity_l1 h3 (fun t ht ↦ (hb t ht).1)
    (fun t ht ↦ (hb t ht).2.le) hτ

/-- The constructed backward endpoint is the SAME evolution's inverse map
at every terminal time modulo its legitimate per-time spatial null set. -/
theorem endpoint_eq_inverse_of_evolution {p : ℝ} {hp : 1 < p} {w₀ : Plane → ℝ}
    (e : LagrangianEulerEvolution p hp w₀) (h1 : MemLp w₀ 1 volume)
    (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    backward e.vorticity τ τ =ᵐ[volume] e.inverseFlow τ := by
  rw [endpoint]
  exact (EvolutionCanonicalFlow.inverse_eq_canonical_inverse e h1 hTop
    (BoundedEvolutionLpRegularity.strongLp_three e h1 hTop hc) τ hτ).symm

end EulerLean.Euler.CanonicalBackwardFlow
