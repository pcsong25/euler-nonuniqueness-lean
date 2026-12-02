import EulerLean.Euler.LocalLpComparison
import EulerLean.Euler.CanonicalSpatialApproximation

/-!
# Actual common local L2 time modulus (6.7)

Source: fixed manuscript PDF65. The actual spatial error is restricted by Holder
from global Lq to local L2; the actual SAME-pressure mollified Euler increment
is restricted from L3. Both genuine memberships precede the norm triangles.
Two spatial errors and the exact inverse-radius time coefficient are combined,
then epsilon=sqrt(|t-s|) gives the literal one-half modulus at EVERY pair of
closed endpoints, including equal times. The explicit constant depends only
on q, the initial L1+Lq bound, the initial support radius and observation ball.
No vorticity infinity norm enters the constant. No assigned time derivative,
weak Euler/FTC, translation, spatial error or increment estimate is assumed.
Time compactness and across-cutoff inverse-flow convergence are separate.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalLocalTimeModulus
open Set Filter MeasureTheory CompactConvolutionLp
open BoundedEulerTimeAverages CompactLabelTransport BoundedEulerTransport
open MollifiedEulerLpTime ScaledSpatialMollifier
open scoped ENNReal Topology

theorem norm_two_add_le {μ : Measure Plane} {f g : Plane → Plane}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm (f+g) 2 μ).toReal ≤ (eLpNorm f 2 μ).toReal+(eLpNorm g 2 μ).toReal := by
  have hb := eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable (by norm_num : (1:ℝ≥0∞)≤2)
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top,hg.eLpNorm_ne_top⟩) hb
  simpa only [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] using hh

theorem local_spatial_error {q : ℝ} (hq : 3≤q) {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hqq : MemLp ω (ENNReal.ofReal q) volume)
    {ε : ℝ} (hε : 0<ε) (r : ℝ) :
    MemLp (fun x => convolve (mollifier ε) (canonicalVelocity ω) x-canonicalVelocity ω x)
      2 (volume.restrict (Metric.ball (0:Plane) r)) ∧
      (eLpNorm (fun x => convolve (mollifier ε) (canonicalVelocity ω) x-canonicalVelocity ω x)
        2 (volume.restrict (Metric.ball (0:Plane) r))).toReal ≤
          ε*(LocalLpComparison.factor q (Metric.ball (0:Plane) r)*
            (RieszLpBounds.largeQConstant*q*(eLpNorm ω (ENNReal.ofReal q) volume).toReal)) := by
  have h := CanonicalSpatialApproximation.canonical_mollifier_error hq h1 hqq hε
  have hl := LocalLpComparison.memLp_and_norm_two_restrict_le (by linarith : 2≤q) h.1
    (Metric.ball (0:Plane) r) measure_ball_ne_top
  refine ⟨hl.1,hl.2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left h.2 (LocalLpComparison.factor_nonneg _ _)).trans_eq (by ring)

def modulusConstant (q M R r : ℝ) : ℝ :=
  2*LocalLpComparison.factor q (Metric.ball (0:Plane) r)*(RieszLpBounds.largeQConstant*q*M)+
    LocalLpComparison.factor 3 (Metric.ball (0:Plane) r)*incrementConstant q M R (MollifierApproximation.mollifier 0)

theorem modulusConstant_nonneg {q M : ℝ} (hq : 0≤q) (hM : 0≤M) (R r : ℝ) :
    0≤modulusConstant q M R r := by
  unfold modulusConstant incrementConstant derivativeL1Bound
  exact add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (LocalLpComparison.factor_nonneg _ _))
      (mul_nonneg (mul_nonneg RieszLpBounds.largeQConstant_pos.le hq) hM))
    (mul_nonneg (LocalLpComparison.factor_nonneg _ _)
      (mul_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (add_nonneg (sq_nonneg _) (BoundedEulerPressureBounds.uniformBound_pos _ _ _).le)))

section Construction
variable {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
  {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0:Plane) R → w₀ a=0)
  {X : ℕ → ℝ → C(Labels R,Plane)}
  (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
  {P : ℝ → Plane → ℝ} (hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P)
include h1 hTop hsupport hX hP

theorem constructed_radius_bound {q M : ℝ} (hq : 3≤q)
    (hM : (eLpNorm w₀ 1 volume).toReal+(eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    {ε : ℝ} (hε : 0<ε) (r : ℝ) {s t : ℝ} (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    MemLp (fun x => BoundedEulerFlow.field w₀ R X t x-BoundedEulerFlow.field w₀ R X s x)
      2 (volume.restrict (Metric.ball (0:Plane) r)) ∧
      (eLpNorm (fun x => BoundedEulerFlow.field w₀ R X t x-BoundedEulerFlow.field w₀ R X s x)
        2 (volume.restrict (Metric.ball (0:Plane) r))).toReal ≤
          2*ε*(LocalLpComparison.factor q (Metric.ball (0:Plane) r)*(RieszLpBounds.largeQConstant*q*M))+
            (|t-s|/ε)*(LocalLpComparison.factor 3 (Metric.ball (0:Plane) r)*
              incrementConstant q M R (MollifierApproximation.mollifier 0)) := by
  let u := BoundedEulerFlow.field w₀ R X
  let v := fun a x => convolve (mollifier ε) (u a) x
  let μ : Measure Plane := volume.restrict (Metric.ball (0:Plane) r)
  have hsp (a : ℝ) (ha : a∈Icc (0:ℝ) 1) :
      MemLp (fun x => v a x-u a x) 2 μ ∧
        (eLpNorm (fun x => v a x-u a x) 2 μ).toReal ≤
          ε*(LocalLpComparison.factor q (Metric.ball (0:Plane) r)*(RieszLpBounds.largeQConstant*q*M)) := by
    have he : u a=canonicalVelocity (vorticity w₀ R X a) :=
      funext (field_eq_canonicalVelocity h1 hTop hsupport hX a ha)
    have hh := local_spatial_error hq (memLp_vorticity h1 hTop hsupport hX 1 a ha)
      (memLp_vorticity h1 hTop hsupport hX (ENNReal.ofReal q) a ha) hε r
    rw [← he] at hh
    have hnorm : (eLpNorm (vorticity w₀ R X a) (ENNReal.ofReal q) volume).toReal ≤ M :=
      (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans
        (BoundedEulerSupport.norm_sum_vorticity_le h1 hTop hsupport hX hM a ha)
    refine ⟨hh.1,hh.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hnorm (mul_nonneg RieszLpBounds.largeQConstant_pos.le (by linarith)))
      (LocalLpComparison.factor_nonneg _ _)) hε.le
  have htime := constructed_scaled_increment_bound h1 hTop hsupport hX hP (by linarith : 2<q) hM
    (MollifierApproximation.contDiff_mollifier 0) (MollifierApproximation.hasCompactSupport_mollifier 0) hε hs ht
  have hloc := LocalLpComparison.memLp_and_norm_two_restrict_le (by norm_num : (2:ℝ)≤3)
    (by simpa only [ENNReal.ofReal_ofNat] using htime.1) (Metric.ball (0:Plane) r) measure_ball_ne_top
  simp only [ENNReal.ofReal_ofNat] at hloc
  change MemLp (fun x => v t x-v s x) 2 μ ∧
    (eLpNorm (fun x => v t x-v s x) 2 μ).toReal ≤
      LocalLpComparison.factor 3 (Metric.ball (0:Plane) r)*
        (eLpNorm (fun x => v t x-v s x) 3 volume).toReal at hloc
  have hmid : (eLpNorm (fun x => v t x-v s x) 2 μ).toReal ≤
      (|t-s|/ε)*(LocalLpComparison.factor 3 (Metric.ball (0:Plane) r)*
        incrementConstant q M R (MollifierApproximation.mollifier 0)) := by
    exact (hloc.2.trans (mul_le_mul_of_nonneg_left htime.2
      (LocalLpComparison.factor_nonneg _ _))).trans_eq (by ring)
  have hlast := hsp s hs
  have hfirst := (hsp t ht).1.neg
  have hid : (fun x => u t x-u s x)=
      (-(fun x => v t x-u t x)+(fun x => v t x-v s x))+(fun x => v s x-u s x) := by
    funext x
    simp only [Pi.add_apply,Pi.neg_apply]
    abel
  have hm := (hfirst.add hloc.1).add hlast.1
  have hb := norm_two_add_le (hfirst.add hloc.1) hlast.1
  have hb' := norm_two_add_le hfirst hloc.1
  rw [eLpNorm_neg] at hb'
  refine ⟨by rw [hid];exact hm,?_⟩
  change (eLpNorm (fun x => u t x-u s x) 2 μ).toReal ≤ _
  rw [hid]
  have hbt := (hsp t ht).2
  nlinarith only [hb,hb',hbt,hlast.2,hmid]

/-- The actual source (6.7) modulus; both spatial errors and the time term
are proved above, and the smoothing radius is chosen as sqrt(|t-s|). -/
theorem constructed_half_holder {q M : ℝ} (hq : 3≤q)
    (hM : (eLpNorm w₀ 1 volume).toReal+(eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    (r : ℝ) {s t : ℝ} (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    MemLp (fun x => BoundedEulerFlow.field w₀ R X t x-BoundedEulerFlow.field w₀ R X s x)
      2 (volume.restrict (Metric.ball (0:Plane) r)) ∧
      (eLpNorm (fun x => BoundedEulerFlow.field w₀ R X t x-BoundedEulerFlow.field w₀ R X s x)
        2 (volume.restrict (Metric.ball (0:Plane) r))).toReal ≤
          modulusConstant q M R r*Real.sqrt |t-s| := by
  by_cases hts : t=s
  · subst t
    constructor
    · simp only [sub_self]
      exact ⟨aestronglyMeasurable_const, by simp⟩
    · simp
  · have hd : 0 < |t-s| := abs_pos.mpr (sub_ne_zero.mpr hts)
    have hε : 0<Real.sqrt |t-s| := Real.sqrt_pos.mpr hd
    have hdiv : |t-s|/Real.sqrt |t-s|=Real.sqrt |t-s| := by
      apply (div_eq_iff hε.ne').mpr
      nlinarith only [Real.sq_sqrt hd.le]
    have hh := constructed_radius_bound h1 hTop hsupport hX hP hq hM hε r hs ht
    rw [hdiv] at hh
    exact ⟨hh.1,hh.2.trans_eq (by unfold modulusConstant;ring)⟩

end Construction
end EulerLean.Euler.CanonicalLocalTimeModulus
