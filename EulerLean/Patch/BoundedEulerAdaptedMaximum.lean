import EulerLean.Patch.PositiveAdaptedMaximum
import EulerLean.Euler.BoundedEulerFlow

/-!
# Actual finite bounded Euler maps supply the compact-radius maximum

Source: the continuous finite Euler representative used on PDF page 80.
Actual bounded compact initial vorticity and the constructed regularized
family discharge joint forward continuity, ALL-label trajectory C1 and
the actual ODE, uniform speed, and every-time measure preservation.
These are then applied to the literal adapted radius, including center
labels. The provided local stream/parameter tube describes the stopped
geometry; no support improvement or maximum differential inequality is
assumed. This module has physical interval [0,1]; arbitrary positive-time
rescaling and the ensuing support comparison remain separate.
-/

noncomputable section
namespace EulerLean.Patch.BoundedEulerAdaptedMaximum

open Set Filter MeasureTheory Euler CompactLabelTransport AdaptedParameterScalar
  SupportRadiusMaterialRate
open scoped ENNReal Topology

/-- Every label of the ACTUAL constructed finite Euler map follows a
genuine C1 trajectory and the ACTUAL velocity at every physical time.
Joint continuity and MP are conclusions of the actual construction. -/
theorem flow_properties {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) R → w₀ x = 0)
    {Xn : ℕ → ℝ → C(Labels R, Plane)}
    (hXn : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (Xn n)) :
    let X := BoundedEulerFlow.forward w₀ R Xn
    let u := BoundedEulerFlow.field w₀ R Xn
    Continuous (fun p : Icc (0 : ℝ) 1 × Plane => X p.1 p.2) ∧
      (∀ x : Plane, ContDiff ℝ 1 (fun t => X t x)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, HasDerivAt (fun s => X s x) (u t (X t x)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, MeasurePreserving (X t) (volume : Measure Plane) volume) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane,
        ‖u t x‖ ≤ (2 * Real.pi + 1) * RegularizedEuler.initialNorm w₀) := by
  let U := (2 * Real.pi + 1) * RegularizedEuler.initialNorm w₀
  let A := 1 + 2 * U
  let C := (28 * Real.pi + 8) * RegularizedEuler.initialNorm w₀
  have hU : 0 ≤ U := mul_nonneg (by positivity) (RegularizedEuler.initialNorm_nonneg w₀)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hA1 : 1 ≤ A := by dsimp only [A]; linarith
  have hbasic : 2 * U ≤ A := by dsimp only [A]; linarith
  have hC : 0 ≤ C := mul_nonneg (by positivity) (RegularizedEuler.initialNorm_nonneg w₀)
  have hp := RegularizedVelocityLimit.limitVelocity_properties h1 hTop hsupport hXn
  have hF : ContinuousOn (Function.uncurry (BoundedEulerFlow.field w₀ R Xn))
      (Icc (0 : ℝ) 1 ×ˢ univ) := hp.2.1
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖BoundedEulerFlow.field w₀ R Xn t x‖ ≤ U := hp.2.2.1
  have hmod : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ A →
      ‖BoundedEulerFlow.field w₀ R Xn t x - BoundedEulerFlow.field w₀ R Xn t y‖ ≤
        C * Osgood.osgoodModulus A ‖x - y‖ := hp.2.2.2 A hA1
  have hf := BoundedEulerFlow.flow_properties h1 hTop hsupport hXn
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  exact ⟨hf.forward_continuous,
    fun x => Osgood.twoTimeFlow_contDiff hU hA hC hbasic hF hspeed hmod hz x,
    fun t ht x => Osgood.twoTimeFlow_hasDerivAt hU hA hC hbasic hF hspeed hmod hz ht x,
    fun t ht => (hf.regularFlow.inverse_at t ht).measurePreserving, hspeed⟩

/-- The actual constructed finite Euler flow discharges every physical
flow hypothesis of the center-safe maximum theorem. The scalar is the
unchanged source rho, not a supplied smooth radius or maximum oracle. -/
theorem absolutelyContinuous_maximum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) R → w₀ x = 0)
    {Xn : ℕ → ℝ → C(Labels R, Plane)}
    (hXn : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (Xn n))
    (ε : ι → ℝ) (i : ι) {Ψ : ℝ × Plane → ℝ}
    {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    {a : ℝ → Parameters ι} (ha : AbsolutelyContinuousOnInterval a 0 1)
    {μ₀ : Plane → ℝ} (hμ1 : MemLp μ₀ 1 volume)
    (hμpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ x) (hμmass : (∫ x : Plane, μ₀ x) = 1)
    (hμs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ K → μ₀ x = 0)
    {O : Set (ℝ × Plane)} (hO : IsOpen O) (hΨ : ContDiffOn ℝ 3 Ψ O)
    (hDomain : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      (a t, BoundedEulerFlow.forward w₀ R Xn t x) ∈ domain i O) :
    let F := fun t x => physicalRadius ε i Ψ (a t, BoundedEulerFlow.forward w₀ R Xn t x)
    AbsolutelyContinuousOnInterval (CompactMaximumAC.maximum F K) 0 1 ∧
      ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
        δ ≤ CompactMaximumAC.maximum (fun s x => F s x ^ 24) K t ∧
        CompactMaximumAC.maximum F K t =
          (CompactMaximumAC.maximum (fun s x => F s x ^ 24) K t) ^ (1 / 24 : ℝ) := by
  have hp := flow_properties h1 hTop hsupport hXn
  have hcont : ContinuousOn (Function.uncurry (BoundedEulerFlow.forward w₀ R Xn))
      (Icc (0 : ℝ) 1 ×ˢ K) := by
    apply (continuousOn_iff_continuous_domRestrict).mpr
    exact hp.1.comp (show Continuous (fun p : Icc (0 : ℝ) 1 ×ˢ K =>
      ((⟨p.1.1, p.2.1⟩ : Icc (0 : ℝ) 1), p.1.2)) by fun_prop)
  have hAC (x : Plane) (_ : x ∈ K) :
      AbsolutelyContinuousOnInterval (fun t => BoundedEulerFlow.forward w₀ R Xn t x) 0 1 :=
    (hp.2.1 x).contDiffOn.absolutelyContinuousOnInterval
  have hJet : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)), ∀ x ∈ K,
      HasDerivAt (fun s => BoundedEulerFlow.forward w₀ R Xn s x)
        (BoundedEulerFlow.field w₀ R Xn t (BoundedEulerFlow.forward w₀ R Xn t x)) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact fun x _ => hp.2.2.1 t (Ioo_subset_Icc_self ht) x
  exact PositiveAdaptedMaximum.absolutelyContinuous_maximum ε i (by norm_num) hK hne ha hcont hAC
    hp.2.2.2.1 hJet (mul_nonneg (by positivity) (RegularizedEuler.initialNorm_nonneg w₀))
    (fun t ht x _ => hp.2.2.2.2 t ht _) hμ1 hμpos hμmass hμs hO hΨ hDomain

end EulerLean.Patch.BoundedEulerAdaptedMaximum
