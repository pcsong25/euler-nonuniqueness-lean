import EulerLean.Patch.AdaptedParameterScalar
import EulerLean.Patch.LocalParameterScalarTransport
import EulerLean.Patch.CenteredRotatingDensity
import EulerLean.Patch.HighMomentInterpolation

/-!
# Actual local adapted-moment transport on the normalized physical interval

Source: PDF pp.78--79. One compact parameter/physical tube is constructed
as the continuous image of [0,1] times the fixed closed reference ball.
Actual separation and genuine exterior smoothness put it inside the open
domain of the ORIGINAL adapted scalar. The local parameter transport
result supplies genuine tested integrability and material FTC.
This is not the quantitative differential inequality (7.7).
-/

noncomputable section
namespace EulerLean.Patch.AdaptedMomentTransport

open Set Filter MeasureTheory Euler AdaptedRadius AdaptedParameterScalar TransportMoment
open scoped ENNReal Topology

def tubeMap {ι : Type*} (b : ι → ℝ → Plane) (θ Ω : ℝ → ℝ) (i : ι) (p : ℝ × Plane) :
    Parameters ι × Plane :=
  (parameterPath b θ Ω p.1, CenteredRotatingDensity.coordinates (b i p.1) (θ p.1) p.2)

def tube {ι : Type*} (b : ι → ℝ → Plane) (θ Ω : ℝ → ℝ) (i : ι) (R : ℝ) :
    Set (Parameters ι × Plane) :=
  tubeMap b θ Ω i '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Plane) R)

/-- Continuity is derived from the actual AC paths on physical time;
no global measurability or regularity of their arbitrary extensions is used. -/
theorem isCompact_tube {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → ℝ → Plane} {θ Ω : ℝ → ℝ}
    (hb : ∀ j, AbsolutelyContinuousOnInterval (b j) 0 1)
    (hθ : AbsolutelyContinuousOnInterval θ 0 1) (hΩ : AbsolutelyContinuousOnInterval Ω 0 1)
    (i : ι) (R : ℝ) : IsCompact (tube b θ Ω i R) := by
  let S := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Plane) R
  have ha : ContinuousOn (parameterPath b θ Ω) (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using (ac_parameterPath hb hθ hΩ).continuousOn
  have hat : ContinuousOn (fun p : ℝ × Plane => parameterPath b θ Ω p.1) S :=
    ha.comp continuousOn_fst (fun _ hp => hp.1)
  have hbt : ContinuousOn (fun p : ℝ × Plane => b i p.1) S :=
    (show ContinuousOn (b i) (Icc (0 : ℝ) 1) by
      simpa only [uIcc_of_le zero_le_one] using (hb i).continuousOn).comp continuousOn_fst (fun _ hp => hp.1)
  have hθt : ContinuousOn (fun p : ℝ × Plane => θ p.1) S :=
    (show ContinuousOn θ (Icc (0 : ℝ) 1) by
      simpa only [uIcc_of_le zero_le_one] using hθ.continuousOn).comp continuousOn_fst (fun _ hp => hp.1)
  have hrot : ContinuousOn (fun p : ℝ × Plane => rotation (Circle.exp (θ p.1)) p.2) S := by
    simpa only [rotation_apply, Circle.coe_exp, Function.comp_def, Pi.mul_def] using
      (((Complex.continuous_ofReal.comp_continuousOn hθt).mul_const Complex.I).cexp.mul continuousOn_snd)
  have hc : ContinuousOn (tubeMap b θ Ω i) S := hat.prodMk (hbt.add hrot)
  exact (isCompact_Icc.prod (isCompact_closedBall (0 : Plane) R)).image_of_continuousOn hc

/-- Fixed radius and actual separation put the ENTIRE compact image
inside the genuine open scalar domain before any time or support point
is chosen. Smoothness is needed only on the provided physical tube. -/
theorem tube_subset_domain {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → ℝ → Plane} {θ Ω : ℝ → ℝ} (i : ι) {R r ell : ℝ}
    (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16) (hRr : R < r)
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, j ≠ i → ell ≤ ‖b i t - b j t‖)
    {U : Set (ℝ × Plane)}
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖x - b i t‖ < r → (t, x) ∈ U) :
    tube b θ Ω i R ⊆ domain i U := by
  rintro p ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
  have hyn : ‖y‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  have hx : ‖CenteredRotatingDensity.coordinates (b i t) (θ t) y - b i t‖ < r := by
    rw [CenteredRotatingDensity.norm_coordinates_sub]
    exact hyn.trans_lt hRr
  exact mem_domain_of_separation i hell hrl (hsep t ht) hx
    (hU t ht _ hx) (hU t ht _ (by simpa only [tubeMap, parameterPath, sub_self, norm_zero] using hr))

/-- Genuine inverse coordinates place every actual support point in
the SAME compact tube; the density representative remains unchanged. -/
theorem ae_mem_tube {ι : Type*} {b : ι → ℝ → Plane} {θ Ω : ℝ → ℝ} (i : ι)
    {μ : ℝ → Plane → ℝ} {R t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (b i t) R → μ t x = 0) :
    ∀ᵐ x ∂(volume : Measure Plane), μ t x ≠ 0 → (parameterPath b θ Ω t, x) ∈ tube b θ Ω i R := by
  filter_upwards [hs] with x hx
  intro hμ
  have hin : x ∈ Metric.closedBall (b i t) R := by_contra fun hn => hμ (hx hn)
  have hy : (CenteredRotatingDensity.coordinates (b i t) (θ t)).symm x ∈ Metric.closedBall (0 : Plane) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right, CenteredRotatingDensity.norm_coordinates_symm,
      dist_eq_norm, sub_zero] using hin
  refine ⟨(t, (CenteredRotatingDensity.coordinates (b i t) (θ t)).symm x), ⟨ht, hy⟩, ?_⟩
  simp only [tubeMap, Homeomorph.apply_symm_apply]

/-- Explicit bridge between the homeomorphic MP coordinates and the
inverse rotation retained in the ORIGINAL adapted-scalar definition. -/
theorem coordinates_symm_eq_inverseRotation (b : Plane) (θ : ℝ) (x : Plane) :
    (CenteredRotatingDensity.coordinates b θ).symm x = rotation (Circle.exp (-θ)) (x - b) := by
  simp only [CenteredRotatingDensity.coordinates_symm_apply, rotation_symm, Circle.exp_neg]

/-- Actual physical tested integrability first, then genuine weighted
MP change of variables identifies the adapted moment of the SAME density
in the actual centered rotating coordinates. -/
theorem moment_eq_rotated_adapted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ℝ → Plane → ℝ) (b : ι → ℝ → Plane) (θ Ω : ℝ → ℝ)
    (i : ι) (Ψ : ℝ × Plane → ℝ) (t : ℝ)
    (hi : Integrable (fun x : Plane => μ t x * scalar ε i Ψ (parameterPath b θ Ω t, x)) volume) :
    let P := regularPointStream ε (fun j => b j t) i (fun x => Ψ (t, x))
    Integrable (fun y : Plane => CenteredRotatingDensity.density (μ t) (b i t) (θ t) y *
      adaptedPower P (b i t) (θ t) (ε i) (Ω t) 12 y) volume ∧
      ParameterScalarTransport.moment (scalar ε i Ψ) (parameterPath b θ Ω) μ t =
        HighMomentInterpolation.adaptedMoment (CenteredRotatingDensity.density (μ t) (b i t) (θ t))
          P (b i t) (θ t) (ε i) (Ω t) := by
  let P := regularPointStream ε (fun j => b j t) i (fun x => Ψ (t, x))
  let f := adaptedPower P (b i t) (θ t) (ε i) (Ω t) 12
  have heq (x : Plane) : scalar ε i Ψ (parameterPath b θ Ω t, x) =
      f ((CenteredRotatingDensity.coordinates (b i t) (θ t)).symm x) := by
    rw [coordinates_symm_eq_inverseRotation]
    rfl
  have hphys : Integrable (fun x : Plane => μ t x • f ((CenteredRotatingDensity.coordinates (b i t) (θ t)).symm x)) volume := by
    simpa only [heq, smul_eq_mul] using hi
  have hrot := CenteredRotatingDensity.weighted_integral (μ t) (b i t) (θ t) f hphys
  refine ⟨by simpa only [smul_eq_mul] using hrot.1, ?_⟩
  simpa only [ParameterScalarTransport.moment, HighMomentInterpolation.adaptedMoment, smul_eq_mul, heq] using hrot.2.symm

/-- ACTUAL adapted scalar material FTC. The compact tube and scalar
regularity are proved inside this theorem. All centroids come from the
same transported family, while Theta and Omega require only AC. The
conclusion retains ORIGINAL scalar, density, velocity and parameter jets. -/
theorem moment_transport {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (htransport : ∀ j, Flow.ExactTransport (μ j) (μ₀ j) X)
    (hμ₀ : ∀ j, Integrable (μ₀ j) volume) (hc : ∀ j, HasCompactSupport (μ₀ j))
    (hμ : ∀ j, AEStronglyMeasurable (Function.uncurry (μ j)) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {M : ℝ} (hM : 0 ≤ M) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u t x‖ ≤ M)
    {θ Ω : ℝ → ℝ} (hθ : AbsolutelyContinuousOnInterval θ 0 1) (hΩ : AbsolutelyContinuousOnInterval Ω 0 1)
    (i : ι) {R r ell : ℝ} (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16) (hRr : R < r)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centroid (μ i) t) R → μ i t x = 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, j ≠ i → ell ≤ ‖centroid (μ i) t - centroid (μ j) t‖)
    {Ψ : ℝ × Plane → ℝ} {S : Set (ℝ × Plane)} (hS : IsOpen S) (hΨ : ContDiffOn ℝ 3 Ψ S)
    (hSTube : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖x - centroid (μ i) t‖ < r → (t, x) ∈ S) :
    let a := parameterPath (fun j => centroid (μ j)) θ Ω
    let P := scalar ε i Ψ
    Integrable (fun x : Plane => μ₀ i x * P (a 0, x)) volume ∧
      Integrable (fun p : ℝ × Plane => μ i p.1 p.2 * fderiv ℝ P (a p.1, p.2) (deriv a p.1, 0))
        (timeMeasure.prod (volume : Measure Plane)) ∧
      Integrable (fun p : ℝ × Plane => μ i p.1 p.2 * fderiv ℝ P (a p.1, p.2) (0, u p.1 p.2))
        (timeMeasure.prod (volume : Measure Plane)) ∧
      Integrable (ParameterScalarTransport.rate P a (μ i) u) timeMeasure ∧
      AbsolutelyContinuousOnInterval (ParameterScalarTransport.moment P a (μ i)) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (ParameterScalarTransport.moment P a (μ i)) (ParameterScalarTransport.rate P a (μ i) u t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x : Plane => μ i t x * P (a t, x)) volume ∧
        ParameterScalarTransport.moment P a (μ i) t = (∫ x : Plane, μ₀ i x * P (a 0, x)) +
          (∫ s in 0..t, ParameterScalarTransport.rate P a (μ i) u s) ∧
        let Pt := regularPointStream ε (fun j => centroid (μ j) t) i (fun x => Ψ (t, x))
        Integrable (fun y : Plane => CenteredRotatingDensity.density (μ i t) (centroid (μ i) t) (θ t) y *
          adaptedPower Pt (centroid (μ i) t) (θ t) (ε i) (Ω t) 12 y) volume ∧
        ParameterScalarTransport.moment P a (μ i) t =
          HighMomentInterpolation.adaptedMoment
            (CenteredRotatingDensity.density (μ i t) (centroid (μ i) t) (θ t))
              Pt (centroid (μ i) t) (θ t) (ε i) (Ω t) := by
  let b : ι → ℝ → Plane := fun j => centroid (μ j)
  have hb (j : ι) : AbsolutelyContinuousOnInterval (b j) 0 1 :=
    (centroid_transport hflow (htransport j) (hμ₀ j) (hc j) (hμ j) hu hM hspeed).2.1
  have ha := ac_parameterPath hb hθ hΩ
  have hK := isCompact_tube hb hθ hΩ i R
  have hKS := tube_subset_domain (b := b) (θ := θ) (Ω := Ω) i hr hell hrl hRr hsep hSTube
  have hm := LocalParameterScalarTransport.moment_transport_local hK (isOpen_domain i hS) hKS
    (contDiffOn_scalar ε i hS hΨ) ha hflow (htransport i) (hμ₀ i) (hc i) (hμ i) hu hM hspeed
    (fun t ht => ae_mem_tube (b := b) (θ := θ) (Ω := Ω) i ht (hs t ht))
  refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, fun t ht => ?_⟩
  have htest := hm.2.2.2.2.2.2 t ht
  have hrot := moment_eq_rotated_adapted ε (μ i) b θ Ω i Ψ t htest.1
  exact ⟨htest.1, htest.2, hrot.1, hrot.2⟩


end EulerLean.Patch.AdaptedMomentTransport
