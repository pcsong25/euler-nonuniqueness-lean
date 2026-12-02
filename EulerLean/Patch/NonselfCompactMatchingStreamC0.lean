import EulerLean.Patch.NonselfClosedRegularity
import EulerLean.Foundation.SpatialJetContinuity
import EulerLean.Patch.CompactMatchingStreamC0

/-!
# Actual compact matching stream for the ORIGINAL finite nonself field

The original SAME canonical RLF/initial tag data and honest current
stopped geometry DERIVE closed-time continuity of every physical spatial
jet, spatial smoothness and actual div/curl. Exact currying identities
supply the literal original field and spatial derivative continuity.
The actual centroid is continuous by its proved transported moment law.

The genuine compact matching constructor then produces ONE scalar and
ONE spatial carrier, fixed before time or receiver, matching the ORIGINAL
signed nonself field and actual spatial Jacobian near the entire smaller
closed receiving tube. ALL remote tags and THREE companions are retained;
ONLY the observed patch is excluded. Source PDF pp.30--32,78--79,86.
No stream, time-jet, derivative/norm certificate or auxiliary-flow oracle
is assumed. The common stopped geometry itself is not constructed here.
-/

noncomputable section
namespace EulerLean.Patch.NonselfCompactMatchingStreamC0
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem exists_compact_stream {T L δ r s ell R : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hmargin : r+s < ell)
    (q : ℝ) (N n : ℕ) (hnN : n ≤ N) (i : Fin 4) (ε : Fin 4 → ℝ)
    (hr : r ≤ δ*Scales.R L n) (hrpos : 0 < r) (hRr : R < r)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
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
    let b := centroid (μ n i)
    let V (p : ℝ × Plane) := HierarchyVelocitySplitting.nonself q L N n i ε (fun k j => μ k j p.1) p.2
    ∃ (P : ℝ × Plane → ℝ) (N : Set (ℝ × Plane)) (B : Set Plane),
      Continuous P ∧ (∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x))) ∧
      Continuous (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2) ∧
      Continuous (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2) ∧
      HasCompactSupport P ∧ IsCompact B ∧ (∀ t x, x ∉ B → P (t,x)=0) ∧ IsOpen N ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall (b t) R, (t,x) ∈ N) ∧
      (∀ p ∈ N, p.1 ∈ Icc (0 : ℝ) T → p.2 ∈ Metric.ball (b p.1) r) ∧
      ∀ p ∈ N, p.1 ∈ Icc (0 : ℝ) T →
        StreamTestDerivatives.streamTest P p=V p ∧
        fderiv ℝ (fun x => StreamTestDerivatives.streamTest P (p.1,x)) p.2=
          fderiv ℝ (fun x => V (p.1,x)) p.2 := by
  let V (p : ℝ × Plane) := HierarchyVelocitySplitting.nonself q L N n i ε (fun k j => μ k j p.1) p.2
  have hData := NonselfClosedRegularity.regularity hT hL hδ hδmax hmargin q N n hnN i ε hr
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hc hμ hlocal hsep hcarrier hCompCarrier
  have hJets := SpatialJetContinuity.continuousOn_field_gradient_hessian (f := V)
    (S := {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centroid (μ n i) p.1) r})
    hData.2.2.1
  have hCentroid := CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
    (htr n hnN i) (memLp_one_iff_integrable.mp (h1 n hnN i)) (hc n hnN i) (hμ n hnN i)
  have hb : ContinuousOn (centroid (μ n i)) (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using hCentroid.2.1.continuousOn
  have hdiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane)
      (hx : x ∈ Metric.ball (centroid (μ n i) t) r) :
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y => V (t,y)) x).toLinearMap=0 := by
    simpa only [Euler.PlanarDivCurl.divergenceMap_apply] using
      (hData.2.2.2.2 t ht x (Metric.ball_subset_closedBall hx)).2.1
  exact CompactMatchingStreamC0.exists_compact_stream hT.le hrpos hRr hb
    hJets.1 hData.2.1 hJets.2.1 hdiv

end EulerLean.Patch.NonselfCompactMatchingStreamC0
