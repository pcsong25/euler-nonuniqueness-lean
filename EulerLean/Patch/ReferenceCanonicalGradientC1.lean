import EulerLean.Patch.PhysicalMovingBallGradientC1
import EulerLean.Patch.StoppedHierarchySeparation

/-!
# Actual remote canonical gradients with an arbitrary continuous reference

Source PDF pp.28--32. The reference Z only localizes the source and
receiving configurations; it is not used to change physical coordinates.
Its closed-time continuity suffices. The actual observer a is AC and
interior C1, as independently derived for original centroids.

The stopped Gaussian separation first gives genuine center clearance
max(R_n,R_k)/2. The receiver r<=delta*R_n and source delta*R_k leave a
strict gap since delta<=1/64. Existing moving-ball canonical transport
then proves the ORIGINAL physical gradient C1 and material identity for
EVERY direction, with genuine signed-row integrability before equality.
No reference derivative/ODE, incoming compact tube, changed canonical
velocity, current norm, material jet or endpoint derivative is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReferenceCanonicalGradientC1
open Set MeasureTheory Euler
open scoped ENNReal Topology

theorem gradient_c1_material {T L δ r : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) {n k : ℕ} (hnk : n ≠ k)
    (hr : r ≤ δ*Scales.R L n) {a Z : ℝ → Plane}
    (ha : AbsolutelyContinuousOnInterval a 0 T) (ha1 : ContDiffOn ℝ 1 a (Ioo 0 T))
    (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    (hlocal : ∀ t ∈ Icc (0 : ℝ) T, a t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : Integrable μ₀ volume) (hCS : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ t y=0) :
    IsOpen (PhysicalMovingBallGradientC1.domain T r a) ∧
      ContDiffOn ℝ 1 (PhysicalMovingBallGradientC1.gradient μ)
        (PhysicalMovingBallGradientC1.domain T r a) ∧
      ∀ p ∈ PhysicalMovingBallGradientC1.domain T r a, ∀ v : Plane,
        Integrable (ExteriorMaterialRate.materialDensity (μ p.1) p.2 v (canonicalVelocity (Ω p.1))) volume ∧
        fderiv ℝ (PhysicalMovingBallGradientC1.gradient μ) p (1,v) =
          ∫ y : Plane, ExteriorMaterialRate.materialDensity (μ p.1) p.2 v (canonicalVelocity (Ω p.1)) y := by
  have hmax : 0 < max (Scales.R L n) (Scales.R L k) :=
    (Scales.R_pos L n).trans_le (le_max_left _ _)
  have hmargin : r+δ*Scales.R L k < max (Scales.R L n) (Scales.R L k)/2 := by
    have hn := mul_le_mul_of_nonneg_left (le_max_left (Scales.R L n) (Scales.R L k)) hδ
    have hk := mul_le_mul_of_nonneg_left (le_max_right (Scales.R L n) (Scales.R L k)) hδ
    have hδM := mul_le_mul_of_nonneg_right hδmax hmax.le
    nlinarith only [hr,hn,hk,hδM,hmax]
  have hb : ContinuousOn (fun t => Z t+(Scales.R L k : Plane)) (Icc (0 : ℝ) T) :=
    hZ.add continuousOn_const
  have hsep (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      max (Scales.R L n) (Scales.R L k)/2 ≤ ‖a t-(Z t+(Scales.R L k : Plane))‖ := by
    have hobs : a t ∈ Metric.closedBall (Z t+(Scales.R L n : Plane)) (2*δ*Scales.R L n) :=
      Metric.closedBall_subset_closedBall
        (by nlinarith only [mul_nonneg hδ (Scales.R_pos L n).le]) (hlocal t ht)
    exact StoppedHierarchySeparation.ball_gap hL hδ hδmax hnk (Z t) (a t)
      (Z t+(Scales.R L k : Plane)) hobs
      (Metric.mem_closedBall_self (mul_nonneg hδ (Scales.R_pos L k).le))
  exact PhysicalMovingBallGradientC1.gradient_c1_material hT hmargin ha ha1 hb hsep
    hflow hΩtr hΩ1 hΩTop htr h1 hCS hμ hcarrier

end EulerLean.Patch.ReferenceCanonicalGradientC1
