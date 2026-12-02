import EulerLean.Foundation.SpacetimeSpatialConvolution
import EulerLean.Euler.CanonicalBounds

/-!
# Actual local canonical velocity equals a genuinely integrable truncated convolution

Source PDF65, identifying the canonical weak limit. The physical kernel is
literally K(x)=x-perp/|x|^2, with NO extra normalization. Its truncation to
every finite ball is genuinely L1 by the proved local kernel estimate.
For a source carried a.e. by B_S and an observation x in B_R, a single
cutoff radius R+max(S,0)+1 contains every nonzero source interaction.

Actual L1/Lq source data with q>2 prove original pointwise integrability
BEFORE any identity. True a.e. carrier information identifies the truncated
row; genuine planar measure preservation then changes variables, retaining
integrability and the value of the actual convolution. No source support,
integrability or canonical-limit identity is assumed for a future limit.
Applying this static lemma to the actual weak limit's proved carrier and
slice L1/Lq bounds, and passing weak pairings, remain separate steps.
-/

noncomputable section
namespace EulerLean.Euler.TruncatedCanonicalConvolution
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

def cutoff (R : ℝ) : Plane → Plane := (ball (0:Plane) R).indicator kernel

theorem stronglyMeasurable_cutoff (R : ℝ) : StronglyMeasurable (cutoff R) :=
  (measurable_kernel.indicator measurableSet_ball).stronglyMeasurable

theorem integrable_cutoff (R : ℝ) : Integrable (cutoff R) volume :=
  (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_kernel_ball R)

theorem canonical_eq {q : ℝ} (hq : 2<q) {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hqq : MemLp ω (ENNReal.ofReal q) volume)
    {R S : ℝ} (hs : ∀ᵐ y ∂volume, y∉closedBall (0:Plane) S → ω y=0)
    {x : Plane} (hx : x∈ball (0:Plane) R) :
    Integrable (fun y:Plane => ω (x-y) • cutoff (R+max S 0+1) y) volume ∧
      canonicalVelocity ω x=∫ y:Plane,ω (x-y) • cutoff (R+max S 0+1) y := by
  have he : (fun y:Plane => ω y • kernel (x-y)) =ᵐ[volume]
      (fun y:Plane => ω y • cutoff (R+max S 0+1) (x-y)) := by
    filter_upwards [hs] with y hy
    by_cases hym : y∈closedBall (0:Plane) S
    · have hn : ‖x-y‖<R+max S 0+1 := by
        have hnx := mem_ball_zero_iff.mp hx
        have hny := mem_closedBall_zero_iff.mp hym
        have htri := norm_sub_le x y
        linarith [le_max_left S 0]
      simp only [cutoff,indicator_of_mem (mem_ball_zero_iff.mpr hn)]
    · simp only [hy hym,zero_smul]
  have hi := (integrable_vorticity_smul_kernel_of_two_lt hq h1 hqq x).congr he
  have hInt := ((volume:Measure Plane).measurePreserving_sub_left x).integrable_comp_of_integrable hi
  have hchange := ((volume:Measure Plane).measurePreserving_sub_left x).integral_comp
    (Homeomorph.subLeft x).measurableEmbedding
    (fun y:Plane => ω y • cutoff (R+max S 0+1) (x-y))
  simp only [Function.comp_def,sub_sub_cancel] at hInt hchange
  exact ⟨hInt,(integral_congr_ae he).trans hchange.symm⟩

end EulerLean.Euler.TruncatedCanonicalConvolution
