import EulerLean.Patch.NonselfPhysicalGradientC1
import EulerLean.Patch.CanonicalCentroidC1
import EulerLean.Patch.TransportedCanonicalReference

/-!
# Actual nonself gradients on the genuine transported centroid tube

Source PDF p.32, the material-gradient field in (4.5). The center paths
are the ORIGINAL raw centroids; their AC/C1 is derived from transport.
The reference is the EXISTING all-label canonical trajectory from zero;
its regularity is derived from initial total one/top data. Neither path
regularity nor a centroid/reference ODE is an incoming hypothesis.

Actual stopped carriers and centroid separation remain geometric inputs.
The full literal nonself field retains every remote and companion patch.
All original signed material rows are integrable before the actual joint
Jacobian identity. Its arbitrary direction may be the actual centroid
derivative, held constant in space. No endpoint or higher-time jet or
quantitative material bound is asserted by this qualitative consumer.
-/

noncomputable section
namespace EulerLean.Patch.TransportedNonselfGradientC1
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem gradient_c1_material {T L δ r s ell : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hmargin : r+s < ell)
    (q : ℝ) (N n : ℕ) (hnN : n ≤ N) (i : Fin 4) (ε : Fin 4 → ℝ)
    (hr : r ≤ δ*Scales.R L n)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k ≤ N, ∀ j, Integrable (μ₀ k j) volume)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hlocal : ∀ t ∈ Icc (0 : ℝ) T, centroid (μ n i) t ∈ Metric.closedBall
      (TransportedCanonicalReference.reference T Ω t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ell ≤ ‖centroid (μ n i) t-centroid (μ n j) t‖)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L k : Plane))
        (δ*Scales.R L k) → μ k j t y=0)
    (hCompCarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (centroid (μ n j) t) s → μ n j t y=0) :
    IsOpen (PhysicalMovingBallGradientC1.domain T r (centroid (μ n i))) ∧
      ContDiffOn ℝ 1 (NonselfPhysicalGradientC1.gradient q L N n i ε μ)
        (PhysicalMovingBallGradientC1.domain T r (centroid (μ n i))) ∧
      ∀ p ∈ PhysicalMovingBallGradientC1.domain T r (centroid (μ n i)), ∀ v : Plane,
        (∀ k ∈ (Finset.range (N+1)).erase n, ∀ j, Integrable (ExteriorMaterialRate.materialDensity
          (fun y => (Scales.Gamma q L k*ε j)*μ k j p.1 y) p.2 v (canonicalVelocity (Ω p.1))) volume) ∧
        (∀ j ∈ Finset.univ.erase i, Integrable (ExteriorMaterialRate.materialDensity
          (fun y => (Scales.Gamma q L n*ε j)*μ n j p.1 y) p.2 v (canonicalVelocity (Ω p.1))) volume) ∧
        fderiv ℝ (NonselfPhysicalGradientC1.gradient q L N n i ε μ) p (1,v) =
          PhysicalHierarchyGradientC1.materialRate q L N n ε μ Ω p v +
            CompanionPhysicalGradientC1.materialRate (Scales.Gamma q L n) ε (μ n) Ω i p v := by
  have hCentroid (j : Fin 4) := CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
    (htr n hnN j) (h1 n hnN j) (hc n hnN j) (hμ n hnN j)
  have hRef := TransportedCanonicalReference.bounds (q := 3)
    (M := (eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ 3 volume).toReal)
    hT (by norm_num) hflow hΩtr hΩ1 hΩTop (by simp)
  have hb (j : Fin 4) : ContinuousOn (centroid (μ n j)) (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using (hCentroid j).2.1.continuousOn
  exact NonselfPhysicalGradientC1.gradient_c1_material hT hL hδ hδmax hmargin q N n hnN i ε hr
    hRef.2.2.1 hRef.1.contDiffOn (fun j => centroid (μ n j)) (hCentroid i).2.1 (hCentroid i).2.2.2.2
    (fun j _ => hb j) hlocal hsep hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hc hμ hcarrier hCompCarrier

end EulerLean.Patch.TransportedNonselfGradientC1
