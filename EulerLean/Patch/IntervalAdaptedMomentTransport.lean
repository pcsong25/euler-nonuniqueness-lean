import EulerLean.Patch.AdaptedMomentTransport
import EulerLean.Patch.IntervalParameterTransport
import EulerLean.Patch.IntervalCentroidTransport

/-!
# Genuine adapted material moment on any positive physical interval

The actual compact parameter tube and actual adapted scalar regularity
are constructed on [0,T] itself. The original flow transports the original
density, and the actual original-time centroid paths supply the parameter.
The resulting moment is identified with the genuine rotating-density
adapted moment at every time. This supplies FTC, not the remaining
quantitative differential inequality or support bootstrap.
-/

noncomputable section
namespace EulerLean.Patch.IntervalAdaptedMomentTransport

open Set Filter MeasureTheory Euler AdaptedRadius AdaptedParameterScalar TransportMoment
open AdaptedMomentTransport
open scoped ENNReal Topology

/-- Positive normalization and its genuine inverse transfer the finite
center-vector AC, with no derivative equation imposed on the paths. -/
theorem ac_centers {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ} (hT : 0 < T)
    {b : ι → ℝ → Plane} (hb : ∀ j, AbsolutelyContinuousOnInterval (b j) 0 T) :
    AbsolutelyContinuousOnInterval (fun t => fun j => b j t) 0 T := by
  have hn := AdaptedParameterScalar.ac_centers (fun j => ACTimeScaling.normalize hT (hb j))
  have hn' : AbsolutelyContinuousOnInterval (fun t => fun j => b j (T * t)) (T⁻¹ * 0) (T⁻¹ * T) := by
    simpa only [mul_zero, inv_mul_cancel₀ hT.ne'] using hn
  have ho := ACTimeScaling.precomp_positive_mul (inv_pos.mpr hT) hn'
  simpa only [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul] using ho

theorem ac_parameterPath {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ} (hT : 0 < T)
    {b : ι → ℝ → Plane} {θ Ω : ℝ → ℝ}
    (hb : ∀ j, AbsolutelyContinuousOnInterval (b j) 0 T)
    (hθ : AbsolutelyContinuousOnInterval θ 0 T) (hΩ : AbsolutelyContinuousOnInterval Ω 0 T) :
    AbsolutelyContinuousOnInterval (parameterPath b θ Ω) 0 T := by
  have hid : AbsolutelyContinuousOnInterval (id : ℝ → ℝ) 0 T :=
    (contDiff_id : ContDiff ℝ 1 (id : ℝ → ℝ)).contDiffOn.absolutelyContinuousOnInterval
  exact absolutelyContinuousOnInterval_prodMk hid
    (absolutelyContinuousOnInterval_prodMk (ac_centers hT hb) (absolutelyContinuousOnInterval_prodMk hθ hΩ))

def tube {ι : Type*} (b : ι → ℝ → Plane) (θ Ω : ℝ → ℝ) (i : ι) (T R : ℝ) :
    Set (Parameters ι × Plane) :=
  tubeMap b θ Ω i '' (Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Plane) R)

/-- Continuity is derived from the actual AC paths on physical time;
no global measurability or regularity of their arbitrary extensions is used. -/
theorem isCompact_tube {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ} (hT : 0 < T)
    {b : ι → ℝ → Plane} {θ Ω : ℝ → ℝ}
    (hb : ∀ j, AbsolutelyContinuousOnInterval (b j) 0 T)
    (hθ : AbsolutelyContinuousOnInterval θ 0 T) (hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (i : ι) (R : ℝ) : IsCompact (tube b θ Ω i T R) := by
  let S := Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Plane) R
  have ha : ContinuousOn (parameterPath b θ Ω) (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using (ac_parameterPath hT hb hθ hΩ).continuousOn
  have hat : ContinuousOn (fun p : ℝ × Plane => parameterPath b θ Ω p.1) S :=
    ha.comp continuousOn_fst (fun _ hp => hp.1)
  have hbt : ContinuousOn (fun p : ℝ × Plane => b i p.1) S :=
    (show ContinuousOn (b i) (Icc (0 : ℝ) T) by
      simpa only [uIcc_of_le hT.le] using (hb i).continuousOn).comp continuousOn_fst (fun _ hp => hp.1)
  have hθt : ContinuousOn (fun p : ℝ × Plane => θ p.1) S :=
    (show ContinuousOn θ (Icc (0 : ℝ) T) by
      simpa only [uIcc_of_le hT.le] using hθ.continuousOn).comp continuousOn_fst (fun _ hp => hp.1)
  have hrot : ContinuousOn (fun p : ℝ × Plane => rotation (Circle.exp (θ p.1)) p.2) S := by
    simpa only [rotation_apply, Circle.coe_exp, Function.comp_def, Pi.mul_def] using
      (((Complex.continuous_ofReal.comp_continuousOn hθt).mul_const Complex.I).cexp.mul continuousOn_snd)
  have hc : ContinuousOn (tubeMap b θ Ω i) S := hat.prodMk (hbt.add hrot)
  exact (isCompact_Icc.prod (isCompact_closedBall (0 : Plane) R)).image_of_continuousOn hc

/-- Fixed radius and actual separation put the ENTIRE compact image
inside the genuine open scalar domain before any time or support point
is chosen. Smoothness is needed only on the provided physical tube. -/
theorem tube_subset_domain {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ}
    {b : ι → ℝ → Plane} {θ Ω : ℝ → ℝ} (i : ι) {R r ell : ℝ}
    (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16) (hRr : R < r)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, j ≠ i → ell ≤ ‖b i t - b j t‖)
    {U : Set (ℝ × Plane)}
    (hU : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖x - b i t‖ < r → (t, x) ∈ U) :
    tube b θ Ω i T R ⊆ domain i U := by
  rintro p ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
  have hyn : ‖y‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  have hx : ‖CenteredRotatingDensity.coordinates (b i t) (θ t) y - b i t‖ < r := by
    rw [CenteredRotatingDensity.norm_coordinates_sub]
    exact hyn.trans_lt hRr
  exact mem_domain_of_separation i hell hrl (hsep t ht) hx
    (hU t ht _ hx) (hU t ht _ (by simpa only [tubeMap, parameterPath, sub_self, norm_zero] using hr))

/-- Genuine inverse coordinates place every actual support point in
the SAME compact tube; the density representative remains unchanged. -/
theorem ae_mem_tube {ι : Type*} {T : ℝ} {b : ι → ℝ → Plane} {θ Ω : ℝ → ℝ} (i : ι)
    {μ : ℝ → Plane → ℝ} {R t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (b i t) R → μ t x = 0) :
    ∀ᵐ x ∂(volume : Measure Plane), μ t x ≠ 0 → (parameterPath b θ Ω t, x) ∈ tube b θ Ω i T R := by
  filter_upwards [hs] with x hx
  intro hμ
  have hin : x ∈ Metric.closedBall (b i t) R := by_contra fun hn => hμ (hx hn)
  have hy : (CenteredRotatingDensity.coordinates (b i t) (θ t)).symm x ∈ Metric.closedBall (0 : Plane) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right, CenteredRotatingDensity.norm_coordinates_symm,
      dist_eq_norm, sub_zero] using hin
  refine ⟨(t, (CenteredRotatingDensity.coordinates (b i t) (θ t)).symm x), ⟨ht, hy⟩, ?_⟩
  simp only [tubeMap, Homeomorph.apply_symm_apply]

/-- The actual adapted material moment on the ORIGINAL physical
interval. Its compact tube, local regularity and true centroid AC are
derived; no adapted moment equation or quantitative growth law is input. -/
theorem moment_transport {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ} (hT : 0 < T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (htransport : ∀ j, Flow.ExactTransportOn T (μ j) (μ₀ j) X)
    (hμ₀ : ∀ j, Integrable (μ₀ j) volume) (hc : ∀ j, HasCompactSupport (μ₀ j))
    (hμ : ∀ j, AEStronglyMeasurable (Function.uncurry (μ j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {M : ℝ} (hM : 0 ≤ M) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ M)
    {θ Ω : ℝ → ℝ} (hθ : AbsolutelyContinuousOnInterval θ 0 T) (hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (i : ι) {R r ell : ℝ} (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16) (hRr : R < r)
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centroid (μ i) t) R → μ i t x = 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, j ≠ i → ell ≤ ‖centroid (μ i) t - centroid (μ j) t‖)
    {Ψ : ℝ × Plane → ℝ} {S : Set (ℝ × Plane)} (hS : IsOpen S) (hΨ : ContDiffOn ℝ 3 Ψ S)
    (hSTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖x - centroid (μ i) t‖ < r → (t, x) ∈ S) :
    let a := parameterPath (fun j => centroid (μ j)) θ Ω
    let P := scalar ε i Ψ
    Integrable (fun x : Plane => μ₀ i x * P (a 0, x)) volume ∧
      Integrable (ParameterScalarTransport.rate P a (μ i) u) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AbsolutelyContinuousOnInterval (ParameterScalarTransport.moment P a (μ i)) 0 T ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (ParameterScalarTransport.moment P a (μ i)) (ParameterScalarTransport.rate P a (μ i) u t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x : Plane => μ i t x * P (a t, x)) volume ∧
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
  have hb (j : ι) : AbsolutelyContinuousOnInterval (b j) 0 T :=
    (IntervalCentroidTransport.centroid_transport hT hflow (htransport j)
      (hμ₀ j) (hc j) (hμ j) hu hM hspeed).2.1
  have hK := isCompact_tube hT hb hθ hΩ i R
  have hKS := tube_subset_domain (b := b) (θ := θ) (Ω := Ω) i hr hell hrl hRr hsep hSTube
  have hm := IntervalParameterTransport.moment_transport_local hT hK (isOpen_domain i hS) hKS
    (contDiffOn_scalar ε i hS hΨ) (ac_parameterPath hT hb hθ hΩ)
    hflow (htransport i) (hμ₀ i) (hc i) (hμ i) hu hM hspeed
    (fun t ht => ae_mem_tube (b := b) (θ := θ) (Ω := Ω) i ht (hs t ht))
  refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, fun t ht => ?_⟩
  have htest := hm.2.2.2.2 t ht
  have hrot := moment_eq_rotated_adapted ε (μ i) b θ Ω i Ψ t htest.1
  exact ⟨htest.1, htest.2, hrot.1, hrot.2⟩

end EulerLean.Patch.IntervalAdaptedMomentTransport
