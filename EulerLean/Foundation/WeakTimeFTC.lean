/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team

Standalone adaptation of selected proofs from the READ-ONLY library
LeanPDE, pinned revision
188c7213dc6d05ac2eb37bfaa612fac638d51d4e, under
PDE/Analysis/Evolution/Time/WeakDerivative/:
Basic.lean SHA256 f01995a4702fa1644758a257690125db5b9f7aa8fcb0cd95115e9ce488968795
LocalConstant.lean SHA256 13e56c383346cc38f5436bf63b62a245bdc00d96596ee8b244647721486d912b
AbsolutelyContinuous.lean SHA256 95c70f1abddf84c2d2842ff2f69d03b2d823d750c812b50f57cd0e36c10f6db5
Primitive.lean SHA256 579649abc03eb7e0378ea2a0af254a1bb65e391321418de06c8ca63d215b00b6
Representative.lean SHA256 447260e10b963a1549bb1c09ed18535d824fa155471f21740b524315b48dc5e2
Bounded.lean SHA256 c0b15ca5deabc294140cab718dc3d0271eb9ac2f3853885f789970d3c5495ec7

Only compact-test integrability, the zero-integral test primitive, zero weak
derivative constancy, primitive integration by parts, and endpoint identification
are retained. The private weak-derivative structure/calculus/representative graph
is omitted. All imports below are primary mathlib. The vector weak identity is
an actual hypothesis to this general calculus lemma, rather than an assigned
classical derivative or a fundamental-theorem hypothesis. Every primitive and
integration by parts is proved here from primary Bochner/absolute-continuity APIs.
-/
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Endpoint FTC for the same continuous weakly differentiable curve

An actual compact-test weak identity and an integrable source identify the
increments of the prescribed continuous Banach-valued curve at every closed
endpoint. No representative change or classical time derivative is assumed.
This is the weak-time calculus prerequisite for source equation (6.7).
-/

noncomputable section
namespace EulerLean.WeakTimeFTC

open Set Filter MeasureTheory
open scoped Topology NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem integrable_smul_test {U : Set ℝ} {f : ℝ → X} {φ : ℝ → ℝ}
    (hf : LocallyIntegrableOn f U volume) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) : Integrable (fun t => φ t • f t) volume := by
  have hi := (hf.integrableOn_compact_subset hs hc).continuousOn_smul hφ.continuousOn hc
  have hsupport : Function.support (fun t => φ t • f t) ⊆ tsupport φ := by
    intro t ht
    by_contra h
    exact ht (by change φ t • f t = 0; rw [image_eq_zero_of_notMem_tsupport h, zero_smul])
  rw [← Set.indicator_eq_self.mpr hsupport]
  exact (integrable_indicator_iff hc.measurableSet).mpr hi

theorem exists_compact_antiderivative {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo a b) (hz : ∫ t, φ t = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioo a b ∧ ∀ t, HasDerivAt ψ (φ t) t := by
  rcases (tsupport φ).eq_empty_or_nonempty with he | hn
  · have hzero : φ = 0 := by
      ext x
      exact image_eq_zero_of_notMem_tsupport (by simp [he])
    subst φ
    exact ⟨0, contDiff_const, hc, hs, fun t => hasDerivAt_const t 0⟩
  obtain ⟨l, hl⟩ := hc.exists_isLeast hn
  obtain ⟨r, hr⟩ := hc.exists_isGreatest hn
  let ψ := fun x => ∫ t in a..x, φ t
  have hd (x : ℝ) : HasDerivAt ψ (φ x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hφ.continuous.intervalIntegrable a x)
      hφ.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hφ.continuous.continuousAt
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun x => (hd x).differentiableAt, ?_⟩
    have heq : deriv ψ = φ := funext fun x => (hd x).deriv
    rwa [heq]
  have hsupport : Function.support ψ ⊆ Icc l r := by
    intro x hx
    by_contra hnot
    apply hx
    change (∫ t in a..x, φ t) = 0
    simp only [mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with hleft | hright
    · apply intervalIntegral.integral_zero_ae
      filter_upwards with t ht
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      exact (not_lt_of_ge (hl.2 hmem))
        (ht.2.trans_lt (max_lt (hs hl.1).1 hleft))
    · rw [intervalIntegral.integral_eq_integral_of_support_subset, hz]
      intro t ht
      have ht' := subset_tsupport φ ht
      exact ⟨(hs ht').1, (hr.2 ht').trans hright.le⟩
  refine ⟨ψ, hψ, HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupport, ?_, hd⟩
  exact (closure_minimal hsupport isClosed_Icc).trans fun _ hx =>
    ⟨(hs hl.1).1.trans_le hx.1, hx.2.trans_lt (hs hr.1).2⟩

variable [CompleteSpace X]

theorem ae_const_of_zero_weak_derivative {a b : ℝ} (hab : a < b) {f : ℝ → X}
    (hf : LocallyIntegrableOn f (Ioo a b) volume)
    (hz : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b → (∫ t, deriv φ t • f t) = 0) :
    ∃ c : X, f =ᵐ[volume.restrict (Ioo a b)] fun _ => c := by
  let bump : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  let ρ : ℝ → ℝ := bump.normed volume
  have hρ : ContDiff ℝ (⊤ : ℕ∞) ρ := bump.contDiff_normed
  have hρcs : HasCompactSupport ρ := bump.hasCompactSupport_normed
  have hρint : Integrable ρ volume := bump.integrable_normed
  have hρone : ∫ t, ρ t = 1 := bump.integral_normed
  have hρsupp : tsupport ρ ⊆ Ioo a b := by
    rw [bump.tsupport_normed_eq, Real.closedBall_eq_Icc]
    intro x hx
    change (a + b) / 2 - (b - a) / 4 ≤ x ∧ x ≤ (a + b) / 2 + (b - a) / 4 at hx
    constructor <;> linarith
  have hρf := integrable_smul_test hf hρ.continuous hρcs hρsupp
  let c : X := ∫ t, ρ t • f t
  refine ⟨c, ?_⟩
  have hzero : ∀ᵐ x ∂volume, x ∈ Ioo a b → f x - c = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.sub (continuous_const.locallyIntegrable.locallyIntegrableOn _))
    intro φ hφ hφcs hφsupp
    have hφint : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hφcs
    have hφf := integrable_smul_test hf hφ.continuous hφcs hφsupp
    let ψ : ℝ → ℝ := fun t => φ t - (∫ s, φ s) * ρ t
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.sub (contDiff_const.mul hρ)
    have hψcs : HasCompactSupport ψ := hφcs.sub hρcs.mul_left
    have hψsupp : tsupport ψ ⊆ Ioo a b :=
      (tsupport_sub _ _).trans (union_subset hφsupp (tsupport_mul_subset_right.trans hρsupp))
    have hψzero : ∫ t, ψ t = 0 := by
      dsimp only [ψ]
      rw [integral_sub hφint (hρint.const_mul _), integral_const_mul, hρone, mul_one, sub_self]
    obtain ⟨χ, hχ, hχcs, hχsupp, hdχ⟩ := exists_compact_antiderivative hψ hψcs hψsupp hψzero
    have hχzero : (∫ t, ψ t • f t) = 0 := by
      have hderiv : deriv χ = ψ := funext fun x => (hdχ x).deriv
      simpa only [hderiv] using hz χ hχ hχcs hχsupp
    have hscaled : Integrable (fun t => (∫ s, φ s) • (ρ t • f t)) volume :=
      hρf.smul (∫ t, φ t)
    have heq : (∫ t, φ t • f t) = (∫ t, φ t) • c := by
      apply sub_eq_zero.mp
      calc
        _ = ∫ t, φ t • f t - (∫ s, φ s) • (ρ t • f t) := by
          rw [integral_sub hφf hscaled, integral_smul]
        _ = ∫ t, ψ t • f t := by
          apply integral_congr_ae
          filter_upwards with t
          simp only [ψ, sub_smul, mul_smul]
        _ = 0 := hχzero
    change (∫ t, φ t • (f t - c)) = 0
    simp_rw [smul_sub]
    rw [integral_sub hφf (hφint.smul_const c), integral_smul_const, heq, sub_self]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hzero] with x hx hmem
  exact sub_eq_zero.mp (hx hmem)

/-- Primary scalar absolute continuity for a primitive with any base point. -/
theorem absolutelyContinuous_scalar_primitive {g : ℝ → ℝ} (hg : Integrable g volume) (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in c..x, g t) a b := by
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => ∫ t in c..a, g t) a b :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  have hfromA : AbsolutelyContinuousOnInterval (fun x => ∫ t in a..x, g t) a b :=
    IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
      hg.intervalIntegrable Set.left_mem_uIcc
  have heq : (fun x => (∫ t in c..a, g t) + ∫ t in a..x, g t) = fun x => ∫ t in c..x, g t :=
    funext fun _ => intervalIntegral.integral_add_adjacent_intervals hg.intervalIntegrable hg.intervalIntegrable
  rw [← heq]
  exact hconst.add hfromA

/-- Genuine weak integration by parts for the Bochner primitive, obtained
from primary scalar AC integration by parts after dual separation. -/
theorem integral_deriv_smul_primitive {g : ℝ → X} (hg : Integrable g volume) (c : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ t, deriv φ t • (∫ s in c..t, g s)) = -(∫ t, φ t • g t) := by
  let F := fun t => ∫ s in c..t, g s
  have hFcont : Continuous F := intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable) c
  have hdφ := (contDiff_infty_iff_deriv.mp hφ).2
  have hFI := integrable_smul_test (hFcont.locallyIntegrable.locallyIntegrableOn univ)
    hdφ.continuous hc.deriv (subset_univ _)
  have hgI := integrable_smul_test (hg.locallyIntegrable.locallyIntegrableOn univ)
    hφ.continuous hc (subset_univ _)
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro ell
  rw [map_neg, ← ell.integral_comp_comm hFI, ← ell.integral_comp_comm hgI]
  simp only [map_smul, smul_eq_mul]
  obtain ⟨r, _, hr⟩ := hc.isBounded.subset_ball_lt (0 : ℝ) (0 : ℝ)
  rw [Real.ball_zero_eq_Ioo] at hr
  have hφa : φ (-r) = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl (-r)) (hr h).1)
  have hφb : φ r = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl r) (hr h).2)
  have hpairEq : ell ∘ F = fun t => ∫ s in c..t, ell (g s) := by
    funext t
    exact (ell.intervalIntegral_comp_comm hg.intervalIntegrable).symm
  have hpairAC : AbsolutelyContinuousOnInterval (ell ∘ F) (-r) r := by
    rw [hpairEq]
    exact absolutelyContinuous_scalar_primitive (ell.integrable_comp hg) c (-r) r
  have hφAC : AbsolutelyContinuousOnInterval φ (-r) r :=
    (hφ.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
  have hpairDeriv : ∀ᵐ t ∂volume, HasDerivAt (ell ∘ F) (ell (g t)) t := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg.locallyIntegrable] with t ht
    exact ell.hasFDerivAt.comp_hasDerivAt t (ht c)
  have hderivIntegral : (∫ t in -r..r, deriv (ell ∘ F) t * φ t) =
      ∫ t in -r..r, ell (g t) * φ t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hpairDeriv] with t ht _
    rw [ht.deriv]
  have hparts := hpairAC.integral_mul_deriv_eq_deriv_mul hφAC
  rw [hφa, hφb, mul_zero, mul_zero, sub_self, zero_sub, hderivIntegral] at hparts
  have hsL : Function.support (fun t => deriv φ t * ell (F t)) ⊆ Ioc (-r) r := by
    intro t ht
    have hd : deriv φ t ≠ 0 := fun he => ht (by simp [he])
    exact Ioo_subset_Ioc_self (hr (tsupport_deriv_subset (subset_tsupport _ (Function.mem_support.mpr hd))))
  have hsR : Function.support (fun t => φ t * ell (g t)) ⊆ Ioc (-r) r := by
    intro t ht
    have hp : φ t ≠ 0 := fun he => ht (by simp [he])
    exact Ioo_subset_Ioc_self (hr (subset_tsupport _ (Function.mem_support.mpr hp)))
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsL,
    ← intervalIntegral.integral_eq_integral_of_support_subset hsR]
  simpa only [Function.comp_apply, mul_comm] using hparts

/-- Actual weak compact tests identify increments of the SAME prescribed
continuous curve, including both temporal endpoints. -/
theorem integral_eq_sub {a b : ℝ} (hab : a < b) {u g : ℝ → X}
    (hu : ContinuousOn u (Icc a b)) (hg : IntegrableOn g (Ioo a b) volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      (∫ t in Ioo a b, deriv φ t • u t) = -(∫ t in Ioo a b, φ t • g t))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (∫ r in s..t, g r) = u t - u s := by
  let G := (Icc a b).indicator g
  have hG : Integrable G volume :=
    ((integrableOn_Icc_iff_integrableOn_Ioo (μ := volume)).mpr hg).integrable_indicator measurableSet_Icc
  let F := fun t => ∫ r in a..t, G r
  have hFcont : Continuous F := intervalIntegral.continuous_primitive (fun _ _ => hG.intervalIntegrable) a
  have huI : LocallyIntegrableOn u (Ioo a b) volume :=
    (hu.integrableOn_Icc.mono_set Ioo_subset_Icc_self).locallyIntegrableOn
  obtain ⟨c, hc⟩ := ae_const_of_zero_weak_derivative hab
    (huI.sub (hFcont.locallyIntegrable.locallyIntegrableOn _)) (by
      intro φ hφ hφcs hφsupp
      have hdφ := (contDiff_infty_iff_deriv.mp hφ).2
      have hsD : tsupport (deriv φ) ⊆ Ioo a b := tsupport_deriv_subset.trans hφsupp
      have hφu := integrable_smul_test huI hdφ.continuous hφcs.deriv hsD
      have hφF := integrable_smul_test (hFcont.locallyIntegrable.locallyIntegrableOn (Ioo a b))
        hdφ.continuous hφcs.deriv hsD
      have heqU : (∫ r, deriv φ r • u r) = ∫ r in Ioo a b, deriv φ r • u r :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hr (hsD h)), zero_smul])).symm
      have heqG : (∫ r, φ r • G r) = ∫ r in Ioo a b, φ r • g r := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b) (fun r hr => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hr (hφsupp h)), zero_smul])]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro r hr
        change φ r • G r = φ r • g r
        rw [show G r = g r from indicator_of_mem (Ioo_subset_Icc_self hr) g]
      change (∫ r, deriv φ r • (u r - F r)) = 0
      simp_rw [smul_sub]
      rw [integral_sub hφu hφF, heqU, hweak φ hφ hφcs hφsupp,
        integral_deriv_smul_primitive hG a hφ hφcs, heqG, sub_self])
  have hae : u =ᵐ[volume.restrict (Icc a b)] fun r => F r + c := by
    apply (ae_restrict_congr_set Ioo_ae_eq_Icc).mp
    filter_upwards [hc] with r hr
    exact (sub_eq_iff_eq_add.mp hr).trans (add_comm _ _)
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae hu (hFcont.add continuous_const).continuousOn
  rw [heq ht, heq hs, add_sub_add_right_eq_sub]
  change (∫ r in s..t, g r) = (∫ r in a..t, G r) - ∫ r in a..s, G r
  rw [intervalIntegral.integral_interval_sub_left hG.intervalIntegrable hG.intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro r hr
  exact (indicator_of_mem (uIcc_subset_Icc hs ht hr) g).symm

/-- An actual bounded weak derivative gives a Lipschitz estimate for the
same curve on the whole closed interval; no endpoint trace is supplied. -/
theorem lipschitzOnWith {a b : ℝ} (hab : a < b) {u g : ℝ → X} {K : ℝ≥0}
    (hu : ContinuousOn u (Icc a b)) (hg : IntegrableOn g (Ioo a b) volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      (∫ t in Ioo a b, deriv φ t • u t) = -(∫ t in Ioo a b, φ t • g t))
    (hbound : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖g t‖ ≤ K) :
    LipschitzOnWith K u (Icc a b) := by
  have hboundcc : ∀ᵐ t ∂volume.restrict (Icc a b), ‖g t‖ ≤ K :=
    (ae_restrict_congr_set Ioo_ae_eq_Icc).mp hbound
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [dist_eq_norm, ← integral_eq_sub hab hu hg hweak ht hs]
  have hinterval : ∀ᵐ r ∂volume, r ∈ uIoc t s → ‖g r‖ ≤ K := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hboundcc] with r hr hrt
    exact hr (uIcc_subset_Icc ht hs (uIoc_subset_uIcc hrt))
  simpa only [Real.dist_eq] using
    intervalIntegral.norm_integral_le_of_norm_le_const_ae hinterval

end EulerLean.WeakTimeFTC
