import EulerLean.Patch.SourceNormalizedCentroidC1

/-!
# Genuine normalized velocity averages and actual centroid jets

Source (3.11), PDF pp.23--24,32--35. Existing exact planar weighted Haar
substitution proves normalized velocity-row integrability BEFORE the
average identity. Component density has probability divisor ONE; the
ENTIRE physical velocity carries tau/d. A genuine original velocity-row
integrability premise is sufficient for the static identity.

The source consumer derives that premise from SAME original canonical
total/tag transport and honest initial data, then identifies the true
normalized centroid derivative with its OWN actual normalized velocity
average at EVERY interior point. No desired ODE, current norm/carrier,
weighted integrability, geometry or endpoint jet is an input there.
-/

noncomputable section
namespace EulerLean.Patch.SourceCentroidRateScaling
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem rate {d : ℝ} (hd : 0 < d) (tin τ s : ℝ)
    (μ : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (hI : Integrable (fun x : Plane => μ (time tin τ s) x • u (time tin τ s) x) volume) :
    let ν := fun z => CanonicalSpatialRescaling.density d 1 (μ (time tin τ z))
    Integrable (fun y : Plane => ν s y • velocity tin τ d u s y) volume ∧
      centroidRate ν (velocity tin τ d u) s=(τ/d) • centroidRate μ u (time tin τ s) := by
  dsimp only
  have h := SpatialDensityMoments.weighted_integral_comp_dilation hd
    (μ (time tin τ s)) (u (time tin τ s)) hI
  have he (y : Plane) : CanonicalSpatialRescaling.density d 1 (μ (time tin τ s)) y •
      velocity tin τ d u s y = (τ/d) •
      (CanonicalSpatialRescaling.density d 1 (μ (time tin τ s)) y • u (time tin τ s) (d • y)) := by
    exact smul_comm _ _ _
  refine ⟨(h.1.smul (τ/d)).congr (Eventually.of_forall fun y => (he y).symm),?_⟩
  change (∫ y : Plane, CanonicalSpatialRescaling.density d 1 (μ (time tin τ s)) y • velocity tin τ d u s y)=_
  rw [integral_congr_ae (Eventually.of_forall he),integral_smul]
  exact congrArg (fun z : Plane => (τ/d) • z) h.2

theorem source_data {T d τ S : ℝ} (hT : 0 < T) (hd : 0 < d) (hτ : 0 < τ)
    (hS : 0 ≤ S) {tin : ℝ} (htin : 0 ≤ tin) (hEnd : tin+τ*S ≤ T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) :
    let u := fun t => canonicalVelocity (Ω t)
    let ν := fun s => CanonicalSpatialRescaling.density d 1 (μ (time tin τ s))
    let un := velocity tin τ d u
    AbsolutelyContinuousOnInterval (centroid ν) 0 S ∧
      ContDiffOn ℝ 1 (centroid ν) (Ioo 0 S) ∧
      (∀ s ∈ Icc (0 : ℝ) S,
        Integrable (fun x : Plane => μ (time tin τ s) x • u (time tin τ s) x) volume ∧
        Integrable (fun y : Plane => ν s y • un s y) volume ∧
        centroidRate ν un s=(τ/d) • centroidRate μ u (time tin τ s)) ∧
      ∀ s ∈ Ioo (0 : ℝ) S, HasDerivAt (centroid ν) (centroidRate ν un s) s := by
  dsimp only
  have hData := SourceNormalizedCentroidC1.source_data hT hd hτ hS htin hEnd
    hflow hΩtr hΩ1 hΩTop htr h1 hTop hc hμ
  have hPhysical := CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop htr
    (memLp_one_iff_integrable.mp h1) hc hμ
  have hTime (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) : time tin τ s ∈ Icc (0 : ℝ) T := by
    dsimp only [time]
    exact ⟨add_nonneg htin (mul_nonneg hτ.le hs.1),
      by linarith only [mul_le_mul_of_nonneg_left hs.2 hτ.le,hEnd]⟩
  have hRates (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) := rate hd tin τ s μ
    (fun t => canonicalVelocity (Ω t)) (hPhysical.2.2.1 _ (hTime s hs))
  refine ⟨hData.1,hData.2.1,?_,?_⟩
  · intro s hs
    exact ⟨hPhysical.2.2.1 _ (hTime s hs),hRates s hs⟩
  · intro s hs
    rw [(hRates s (Ioo_subset_Icc_self hs)).2]
    exact hData.2.2.2 s hs

end EulerLean.Patch.SourceCentroidRateScaling
