import EulerLean.Foundation.CompactMaximumDerivativeAC
import EulerLean.Patch.CompactScalarRegularity
import EulerLean.Patch.ParameterScalarTransport
import EulerLean.Foundation.ACTimeScaling
import EulerLean.Foundation.TimeScalingFTC
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Actual compact label-scalar maxima on the original physical interval

Source: the compact transported-support argument on PDF page 80.
The parameter and each actual label trajectory are AC. Joint continuity
constructs their genuine compact parameter/physical image. A provided
local C1 scalar is extended on a neighborhood of that image, deriving
the Lipschitz and derivative bounds used below. The original scalar and
its actual full derivative remain in every conclusion.

This is an analytic label-flow application, not a support estimate or
an assertion that an arbitrary AE flow representative has all-label
trajectory regularity. The continuous finite Euler representative and
the adapted-radius specialization remain separate applications.
-/

noncomputable section
namespace EulerLean.Patch.CompactLabelScalarMaximum

open Set Filter MeasureTheory Euler
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : Type*} [TopologicalSpace A]

def labelScalar (P : E × Plane → ℝ) (a : ℝ → E) (X : ℝ → A → Plane)
    (t : ℝ) (x : A) : ℝ := P (a t, X t x)

def tube (a : ℝ → E) (X : ℝ → A → Plane) (T : ℝ) (K : Set A) : Set (E × Plane) :=
  (fun p : ℝ × A => (a p.1, X p.1 p.2)) '' (Icc (0 : ℝ) T ×ˢ K)

/-- The original finite-dimensional parameter derivative has a genuine
integrable norm. The full positive time factor is removed only through
the proved integral substitution theorem. -/
theorem integrable_norm_deriv {T : ℝ} (hT : 0 < T) {a : ℝ → E}
    (ha : AbsolutelyContinuousOnInterval a 0 T) :
    Integrable (fun t => ‖deriv a t‖) ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  have hn := (ParameterScalarTransport.integrable_deriv_parameter (ACTimeScaling.normalize hT ha)).norm
  apply TimeScalingFTC.integrable_original hT hn
  intro t
  simp only [deriv_comp_mul_left, norm_smul, Real.norm_of_nonneg hT.le]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem isCompact_tube {T : ℝ} (hT : 0 ≤ T) {a : ℝ → E} {X : ℝ → A → Plane}
    {K : Set A} (hK : IsCompact K) (ha : AbsolutelyContinuousOnInterval a 0 T)
    (hX : ContinuousOn (Function.uncurry X) (Icc (0 : ℝ) T ×ˢ K)) :
    IsCompact (tube a X T K) := by
  have hca : ContinuousOn a (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT] using ha.continuousOn
  exact (isCompact_Icc.prod hK).image_of_continuousOn
    ((hca.comp continuousOn_fst (fun _ hp => hp.1)).prodMk hX)

/-- Genuine local scalar regularity and actual label jets supply one
integrable derivative control BEFORE every label. The resulting compact
maximum is AC; neither that AC nor a scalar derivative bound is an input. -/
theorem exists_uniform_control {T : ℝ} (hT : 0 < T) {K : Set A}
    (hK : IsCompact K) (hne : K.Nonempty) {a : ℝ → E}
    (ha : AbsolutelyContinuousOnInterval a 0 T) {X : ℝ → A → Plane}
    (hX : ContinuousOn (Function.uncurry X) (Icc (0 : ℝ) T ×ˢ K))
    (hAC : ∀ x ∈ K, AbsolutelyContinuousOnInterval (fun t => X t x) 0 T)
    {u : ℝ → Plane → Plane}
    (hjets : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      ∀ x ∈ K, HasDerivAt (fun s => X s x) (u t (X t x)) t)
    {U : ℝ} (hU : 0 ≤ U)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ K, ‖u t (X t x)‖ ≤ U)
    {P : E × Plane → ℝ} {S : Set (E × Plane)} (hS : IsOpen S)
    (hP : ContDiffOn ℝ 1 P S)
    (hDomain : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ K, (a t, X t x) ∈ S) :
    ∃ C ≥ 0,
      Integrable (fun t => C * (‖deriv a t‖ + U)) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ x ∈ K, AbsolutelyContinuousOnInterval (fun t => labelScalar P a X t x) 0 T) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ x ∈ K,
        HasDerivAt (fun s => labelScalar P a X s x)
          (fderiv ℝ P (a t, X t x) (deriv a t, u t (X t x))) t ∧
        |fderiv ℝ P (a t, X t x) (deriv a t, u t (X t x))| ≤ C * (‖deriv a t‖ + U)) ∧
      AbsolutelyContinuousOnInterval (CompactMaximumAC.maximum (labelScalar P a X) K) 0 T := by
  let M := tube a X T K
  have hM : IsCompact M := isCompact_tube hT.le hK ha hX
  have hMS : M ⊆ S := by
    rintro _ ⟨p, hp, rfl⟩
    exact hDomain p.1 hp.1 p.2 hp.2
  obtain ⟨Pe, N, hPe, _, _, hN, hMN, _, hval, hjet⟩ :=
    CompactScalarRegularity.exists_extension hM hS hMS hP
  obtain ⟨B, hBound⟩ := hM.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn (fun p : E × Plane => p) M)
  have hImage {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {x : A} (hx : x ∈ K) : (a t, X t x) ∈ M :=
    ⟨(t, x), ⟨ht, hx⟩, rfl⟩
  have hBall {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {x : A} (hx : x ∈ K) :
      (a t, X t x) ∈ Metric.closedBall (0 : E × Plane) B := by
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right, id_eq] using
      (hBound _ (hImage ht hx)))
  obtain ⟨C, hC, hb, L, hLip⟩ := ParameterScalarTransport.exists_scalar_bounds hPe B
  have hPairVal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : A) (hx : x ∈ K) :
      Pe (a t, X t x) = P (a t, X t x) := hval (hMN (hImage ht hx))
  have hScalarAC (x : A) (hx : x ∈ K) :
      AbsolutelyContinuousOnInterval (fun t => labelScalar P a X t x) 0 T := by
    have heAC := RadialMomentRate.ac_comp_lipschitzOn
      (absolutelyContinuousOnInterval_prodMk ha (hAC x hx)) hLip
      (fun t ht => hBall (by simpa only [uIcc_of_le hT.le] using ht) hx)
    rw [absolutelyContinuousOnInterval_iff] at heAC ⊢
    intro ε hε
    obtain ⟨δ, hδ, hcontrol⟩ := heAC ε hε
    refine ⟨δ, hδ, ?_⟩
    intro intervals hinter hlen
    have heq (j : ℕ) (hj : j ∈ Finset.range intervals.1) :
        dist (labelScalar P a X (intervals.2 j).1 x) (labelScalar P a X (intervals.2 j).2 x) =
          dist (Pe (a (intervals.2 j).1, X (intervals.2 j).1 x))
            (Pe (a (intervals.2 j).2, X (intervals.2 j).2 x)) := by
      rw [hPairVal _ (by simpa only [uIcc_of_le hT.le] using (hinter.1 j hj).1) x hx,
        hPairVal _ (by simpa only [uIcc_of_le hT.le] using (hinter.1 j hj).2) x hx]
      rfl
    simpa only [Finset.sum_congr rfl heq] using hcontrol intervals hinter hlen
  have hda : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt a (deriv a t) t := by
    have hh := ha.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    filter_upwards [hh.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact (ht (by simpa only [uIcc_of_le hT.le] using Ioo_subset_Icc_self htm)).hasDerivAt
  have hd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ x ∈ K,
      HasDerivAt (fun s => labelScalar P a X s x)
          (fderiv ℝ P (a t, X t x) (deriv a t, u t (X t x))) t ∧
      |fderiv ℝ P (a t, X t x) (deriv a t, u t (X t x))| ≤ C * (‖deriv a t‖ + U) := by
    filter_upwards [hda, hjets, ae_restrict_mem measurableSet_Ioo] with t hta htx htime
    intro x hx
    have ht : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htime
    have hpoint : (a t, X t x) ∈ S := hDomain t ht x hx
    have hDp := (hP.contDiffAt (hS.mem_nhds hpoint)).differentiableAt (by norm_num)
    refine ⟨hDp.hasFDerivAt.comp_hasDerivAt t (hta.prodMk (htx x hx)), ?_⟩
    have hJet := hjet (hMN (hImage ht hx))
    rw [← hJet]
    apply (show |fderiv ℝ Pe _ _| ≤ ‖fderiv ℝ Pe (a t, X t x)‖ * ‖(deriv a t, u t (X t x))‖ from by
      simpa only [Real.norm_eq_abs] using (fderiv ℝ Pe (a t, X t x)).le_opNorm _).trans
    have hDir : ‖(deriv a t, u t (X t x))‖ ≤ ‖deriv a t‖ + U := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right hU)
        ((hspeed t ht x hx).trans (le_add_of_nonneg_left (norm_nonneg _)))
    exact mul_le_mul (hb _ (hBall ht hx)).2 hDir (norm_nonneg _) hC
  have hi : Integrable (fun t => C * (‖deriv a t‖ + U)) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    ((integrable_norm_deriv hT ha).add (integrable_const U)).const_mul C
  refine ⟨C, hC, hi, hScalarAC, hd, ?_⟩
  apply CompactMaximumDerivativeAC.absolutelyContinuous_maximum hT.le hK hne
  · intro t ht
    have hXs : ContinuousOn (X t) K := hX.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨ht, hx⟩)
    exact hP.continuousOn.comp (continuousOn_const.prodMk hXs) (fun x hx => hDomain t ht x hx)
  · exact hScalarAC
  · exact hi
  · filter_upwards [hd] with t ht
    intro x hx
    rw [(ht x hx).1.deriv]
    exact (ht x hx).2

end EulerLean.Patch.CompactLabelScalarMaximum
