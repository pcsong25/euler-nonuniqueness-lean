import EulerLean.Foundation.Plane
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import EulerLean.Euler.ParametricStreamFunction

/-!
# Actual compact support after normalizing an exterior-constant stream

The exterior of a planar disk is a continuous image of a radial interval
times the connected unit circle. A genuine scalar derivative vanishing
there therefore gives an actual exterior constant. Subtracting its value
at one fixed exterior point leaves support inside the disk. These are
calculus/support consequences, not an assumed stream construction.
-/

noncomputable section

namespace EulerLean.Euler.CompactStreamSupport

open Set Filter
open scoped Topology

theorem isPreconnected_exterior {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected {x : Plane | R < ‖x‖} := by
  have hdim : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank]
    norm_num [Complex.finrank_real_complex]
  let A : Set (ℝ × Plane) := Ioi R ×ˢ Metric.sphere (0 : Plane) 1
  let f : ℝ × Plane → Plane := fun p => p.1 • p.2
  have hA : IsPreconnected A :=
    isPreconnected_Ioi.prod (isPreconnected_sphere hdim 0 1)
  have hf : Continuous f := continuous_fst.smul continuous_snd
  have himage : f '' A = {x : Plane | R < ‖x‖} := by
    ext x
    constructor
    · rintro ⟨⟨r, z⟩, ⟨hr, hz⟩, rfl⟩
      have hz1 : ‖z‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
      change R < ‖r • z‖
      rw [norm_smul, Real.norm_of_nonneg (hR.trans hr.le), hz1, mul_one]
      exact hr
    · intro hx
      have hx0 : 0 < ‖x‖ := hR.trans_lt hx
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, ?_⟩
      · simp only [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
        exact inv_mul_cancel₀ hx0.ne'
      · change ‖x‖ • (‖x‖⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
  rw [← himage]
  exact hA.image f hf.continuousOn

/-- Actual zero spatial derivative on the connected exterior gives equality
with a fixed exterior value. No constancy conclusion is an input. -/
theorem eq_on_exterior_of_fderiv_eq_zero {P : Plane → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hP : Differentiable ℝ P)
    (hD : ∀ x : Plane, R < ‖x‖ → fderiv ℝ P x = 0)
    {a : Plane} (ha : R < ‖a‖) :
    ∀ x : Plane, R < ‖x‖ → P x = P a := by
  have hopen : IsOpen {x : Plane | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  exact fun x hx => hopen.is_const_of_fderiv_eq_zero (isPreconnected_exterior hR)
    hP.differentiableOn (fun z hz => hD z hz) hx ha

/-- The normalized actual scalar primitive is supported inside the given
closed disk, hence has genuinely compact support. -/
theorem hasCompactSupport_normalized {P : Plane → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hP : Differentiable ℝ P)
    (hD : ∀ x : Plane, R < ‖x‖ → fderiv ℝ P x = 0)
    {a : Plane} (ha : R < ‖a‖) :
    HasCompactSupport (fun x : Plane => P x - P a) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Plane) R)
  intro x hx
  have hnorm : R < ‖x‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  exact sub_eq_zero.mpr (eq_on_exterior_of_fderiv_eq_zero hR hP hD ha x hnorm)

/-- Subtract one fixed exterior value, retaining the actual time parameter. -/
def normalized (P : ℝ × Plane → ℝ) (a : Plane) (p : ℝ × Plane) : ℝ :=
  P p - P (p.1, a)

theorem contDiff_normalized {P : ℝ × Plane → ℝ} {n : ℕ∞}
    (hP : ContDiff ℝ n P) (a : Plane) : ContDiff ℝ n (normalized P a) :=
  hP.sub (hP.comp (contDiff_fst.prodMk contDiff_const))

/-- Spatial zero derivatives outside the actual space/time support give
literal support containment for the normalized primitive. -/
theorem tsupport_normalized_subset {P : ℝ × Plane → ℝ} {R s t : ℝ}
    (hR : 0 ≤ R) (hP : ∀ q : ℝ, Differentiable ℝ (fun x : Plane => P (q, x)))
    (hspace : ∀ q : ℝ, ∀ x : Plane, R < ‖x‖ → fderiv ℝ (fun z => P (q, z)) x = 0)
    (htime : ∀ q : ℝ, q ∉ Icc s t → ∀ x : Plane, fderiv ℝ (fun z => P (q, z)) x = 0)
    {a : Plane} (ha : R < ‖a‖) :
    tsupport (normalized P a) ⊆ Icc s t ×ˢ Metric.closedBall (0 : Plane) R := by
  apply closure_minimal _ (isClosed_Icc.prod Metric.isClosed_closedBall)
  intro p hp
  by_contra hn
  apply hp
  change P p - P (p.1, a) = 0
  apply sub_eq_zero.mpr
  by_cases hq : p.1 ∈ Icc s t
  · have hx : p.2 ∉ Metric.closedBall (0 : Plane) R := fun hx => hn ⟨hq, hx⟩
    have hxnorm : R < ‖p.2‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    exact eq_on_exterior_of_fderiv_eq_zero hR (hP p.1) (hspace p.1) ha p.2 hxnorm
  · exact is_const_of_fderiv_eq_zero (hP p.1) (htime p.1 hq) p.2 a

/-- An actual smooth divergence-free spacetime velocity, vanishing outside
a compact time interval and disk, has an actual smooth compact scalar
primitive with the same time/space support bounds. -/
theorem exists_compact_smooth_stream {V : ℝ × Plane → Plane} {R s t : ℝ}
    (hR : 0 ≤ R) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hdiv : ∀ q : ℝ, ∀ x : Plane,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (q, z)) x).toLinearMap = 0)
    (hspace : ∀ q : ℝ, ∀ x : Plane, R < ‖x‖ → V (q, x) = 0)
    (htime : ∀ q : ℝ, q ∉ Icc s t → ∀ x : Plane, V (q, x) = 0) :
    ∃ ψ : ℝ × Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Icc s t ×ˢ Metric.closedBall (0 : Plane) R ∧
      ∀ q : ℝ, ∀ x : Plane, perp (gradient (fun z => ψ (q, z)) x) = V (q, x) := by
  let P := ParametricStreamFunction.stream V 0
  let a : Plane := (R + 1) • (1 : Plane)
  have ha : R < ‖a‖ := by
    simp only [a, norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by linarith : 0 ≤ R + 1)]
    linarith
  have hP := ParametricStreamFunction.contDiff_stream hV (0 : Plane)
  have hPd (q : ℝ) : Differentiable ℝ (fun z : Plane => P (q, z)) :=
    (hP.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hd (q : ℝ) (x : Plane) :
      HasFDerivAt (fun z => P (q, z)) (LocalStreamFunction.formMap (V (q, x))) x :=
    ParametricStreamFunction.hasFDerivAt_spatial_stream hV 0 hdiv q x
  have hDspace (q : ℝ) (x : Plane) (hx : R < ‖x‖) : fderiv ℝ (fun z => P (q, z)) x = 0 := by
    rw [(hd q x).fderiv, hspace q x hx, map_zero]
  have hDtime (q : ℝ) (hq : q ∉ Icc s t) (x : Plane) : fderiv ℝ (fun z => P (q, z)) x = 0 := by
    rw [(hd q x).fderiv, htime q hq x, map_zero]
  have hsupp := tsupport_normalized_subset hR hPd hDspace hDtime ha
  refine ⟨normalized P a, contDiff_normalized hP a,
    (isCompact_Icc.prod (isCompact_closedBall (0 : Plane) R)).of_isClosed_subset
      (isClosed_tsupport _) hsupp, hsupp, ?_⟩
  intro q x
  have hψ : HasFDerivAt (fun z => normalized P a (q, z))
      (LocalStreamFunction.formMap (V (q, x))) x := (hd q x).sub_const (P (q, a))
  have hg : gradient (fun z => normalized P a (q, z)) x = -perp (V (q, x)) :=
    (hasGradientAt_iff_hasFDerivAt.mpr hψ).gradient
  rw [hg, perp_neg, perp_perp, neg_neg]

end EulerLean.Euler.CompactStreamSupport
