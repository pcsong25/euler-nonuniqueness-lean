import EulerLean.Foundation.PlaneMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Genuine contractive restriction of Lp classes and compatible local limits

Source PDF65, compatibility of the actual local-L2 limits in Lemma6.3.
The primary `LpToLpOfMeasureLeSMul` operator already constructs a genuine
continuous linear map between dominated measures, including AE independence
of representatives and the finite operator norm. Its specialization to
domination by ONE gives the contractive restriction used here. No private
proof or additional measure-change construction is imported.

The same actual representative sequence converging in both quotient spaces
has compatible limits by continuity and uniqueness of the limit. The ball
wrapper keeps the two distinct restricted planar measures explicit; they
are never treated as definitionally equal. A common global representative
and a canonical weak Euler limit remain separate obligations.
-/

noncomputable section
namespace EulerLean.LocalLpRestriction

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ ν κ : Measure α}

def restrict (hμν : μ ≤ ν) : Lp E p ν →L[ℝ] Lp E p μ :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa only [one_smul] using hμν)

theorem coeFn_restrict (hμν : μ ≤ ν) (f : Lp E p ν) : restrict hμν f =ᵐ[μ] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa only [one_smul] using hμν) f

theorem norm_restrict_le_one (hμν : μ ≤ ν) : ‖(restrict hμν : Lp E p ν →L[ℝ] Lp E p μ)‖ ≤ 1 := by
  simpa only [restrict, ENNReal.toReal_one, Real.one_rpow] using
    (Lp.norm_LpToLpOfMeasureLeSMul_le (E := E) (p := p) (c := 1)
      (by simp) (by simpa only [one_smul] using hμν))

theorem norm_restrict_apply_le (hμν : μ ≤ ν) (f : Lp E p ν) : ‖restrict hμν f‖ ≤ ‖f‖ := by
  let R : Lp E p ν →L[ℝ] Lp E p μ := restrict hμν
  have hR : ‖R‖ ≤ 1 := norm_restrict_le_one (E := E) (p := p) hμν
  change ‖R f‖ ≤ ‖f‖
  calc
    _ ≤ ‖R‖ * ‖f‖ := R.le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hR (norm_nonneg f)
    _ = _ := one_mul _

/-- The actual representative is preserved, with both genuine membership guards. -/
theorem restrict_toLp (hμν : μ ≤ ν) {f : α → E} (hf : MemLp f p ν) :
    restrict hμν (hf.toLp f) = (hf.mono_measure hμν).toLp f := by
  apply Lp.ext
  exact (coeFn_restrict hμν (hf.toLp f)).trans
    ((hf.coeFn_toLp.filter_mono (ae_mono hμν)).trans (hf.mono_measure hμν).coeFn_toLp.symm)

theorem restrict_trans (hμν : μ ≤ ν) (hνκ : ν ≤ κ) :
    (restrict hμν : Lp E p ν →L[ℝ] Lp E p μ).comp (restrict hνκ) = restrict (hμν.trans hνκ) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  exact (coeFn_restrict hμν (restrict hνκ f)).trans
    (((coeFn_restrict hνκ f).filter_mono (ae_mono hμν)).trans
      (coeFn_restrict (hμν.trans hνκ) f).symm)

/-- Continuity forces compatibility of two limits of the SAME actual fields. -/
theorem limits_compatible {ι : Type*} {l : Filter ι} [NeBot l]
    (hμν : μ ≤ ν) {f : ι → α → E} (hf : ∀ i, MemLp (f i) p ν)
    {F : Lp E p ν} {G : Lp E p μ}
    (hF : Tendsto (fun i => (hf i).toLp (f i)) l (𝓝 F))
    (hG : Tendsto (fun i => ((hf i).mono_measure hμν).toLp (f i)) l (𝓝 G)) :
    restrict hμν F = G := by
  have ht := ((restrict hμν).continuous.tendsto F).comp hF
  simp_rw [Function.comp_def, restrict_toLp] at ht
  exact tendsto_nhds_unique ht hG

theorem limits_ae_eq {ι : Type*} {l : Filter ι} [NeBot l]
    (hμν : μ ≤ ν) {f : ι → α → E} (hf : ∀ i, MemLp (f i) p ν)
    {F : Lp E p ν} {G : Lp E p μ}
    (hF : Tendsto (fun i => (hf i).toLp (f i)) l (𝓝 F))
    (hG : Tendsto (fun i => ((hf i).mono_measure hμν).toLp (f i)) l (𝓝 G)) :
    (F : α → E) =ᵐ[μ] G := by
  have heq := coeFn_restrict hμν F
  rw [limits_compatible hμν hf hF hG] at heq
  exact heq.symm

/-- Exact restriction between the actual quotient spaces on nested planar balls. -/
def ball {r R : ℝ} (hrR : r ≤ R) :
    Lp Plane 2 (volume.restrict (Metric.ball (0 : Plane) R)) →L[ℝ]
      Lp Plane 2 (volume.restrict (Metric.ball (0 : Plane) r)) :=
  restrict (Measure.restrict_mono (Metric.ball_subset_ball hrR) le_rfl)

theorem ball_limits_compatible {ι : Type*} {l : Filter ι} [NeBot l]
    {r R : ℝ} (hrR : r ≤ R) {f : ι → Plane → Plane}
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict (Metric.ball (0 : Plane) R)))
    {F : Lp Plane 2 (volume.restrict (Metric.ball (0 : Plane) R))}
    {G : Lp Plane 2 (volume.restrict (Metric.ball (0 : Plane) r))}
    (hF : Tendsto (fun i => (hf i).toLp (f i)) l (𝓝 F))
    (hG : Tendsto (fun i => ((hf i).mono_measure
      (Measure.restrict_mono (Metric.ball_subset_ball hrR) le_rfl)).toLp (f i)) l (𝓝 G)) :
    ball hrR F = G := limits_compatible _ hf hF hG

end EulerLean.LocalLpRestriction
