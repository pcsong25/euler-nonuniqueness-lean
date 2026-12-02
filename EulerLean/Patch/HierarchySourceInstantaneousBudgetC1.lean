import EulerLean.Patch.HierarchyNormalizedSourceSpatialBounds
import EulerLean.Patch.SourceNormalizedRotationBound
import EulerLean.Patch.SourceRotationBudget

/-!
# Actual closed-time instantaneous hierarchy source budget

Frozen source PDF pp.23--24,33--35,(3.11)--(3.12),(4.9). SAME original
canonical-total/tag transport and INITIAL finite partition identify the
literal unit-epsilon normalized exterior of the WHOLE observed cluster.
Actual gradient raw finiteness precedes its finite-real norm bound. BOTH
weighted first moments precede actual density-centroid/action identities,
so the literal normalized negative rotation has magnitude at most2.
The genuine pointwise cap supplies boundedness of the actual closed-time
image BEFORE its real supremum. No disk, variance, phase path, time jet,
rotation/norm cap, bounded-image or supremum certificate is supplied.
Contained original clocks, endpoints and zero durations are retained.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceInstantaneousBudgetC1
open Set Filter MeasureTheory Euler MaterialStreamHessian ClusterCorrectedTransport SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem bound {T q L δ r : ℝ} (hT : 0 ≤ T) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hr : 0 < r)
    {n N : ℕ} (hnN : n ≤ N) (hMargin : 4*(Scales.d q L n*r) < δ*Scales.R L n)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1)
    {Z : ℝ → Plane} (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ k j y)
    (hmass : ∀ k ≤ N, ∀ j, (∫ y : Plane, μ₀ k j y)=1)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t y=0)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, centers (μ n) i t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n)) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    ∀ tin S : ℝ, 0 ≤ tin → 0 ≤ S → tin+τ*S ≤ T →
      let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
      let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
      let Vn := ClusterVarianceDynamics.exteriorField ε ν un
      let O := fun s => τ*SourceActionRotationC0.rotation τ d (μ n) (time tin τ s)
      (∀ s ∈ Icc (0 : ℝ) S, ∃ A U V θ : ℝ, ∃ ξ : Plane,
        |A-1| ≤ 1/16 ∧ |U| ≤ 1/16 ∧ |V| ≤ 1/16 ∧
        Vortex.CenteredChart.axesCLM (fun j => centers ν j s)=
          Vortex.FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ))) →
      (∀ s ∈ Icc (0 : ℝ) S,
        eLpNorm (fun y => spatialJacobian (Function.uncurry Vn) (s,y)) ⊤
          ((volume : Measure Plane).restrict
            (SourceExteriorNormIdentification.neighborhood (2*r) (centers ν) s)) < ⊤ ∧
        |O s| ≤ 2 ∧
        SourceExteriorNormIdentification.spatialNorm (2*r) (centers ν) Vn s ≤ 64*(Scales.h L)^2 ∧
        SourceRotationBudget.instantaneous r ν Vn O s ≤ 2+64*(Scales.h L)^2) ∧
        BddAbove (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0 : ℝ) S) ∧
        sSup (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0 : ℝ) S) ≤ 2+64*(Scales.h L)^2 := by
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  have hd : 0 < d := Scales.d_pos q L n
  have hτ : 0 < τ := Scales.tau_pos q L n
  have hSpatial := HierarchyNormalizedSourceSpatialBounds.norm_bounds hT hq hL hScale hδ hδmax
    hr hnN hMargin ε hε hZ hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass hcarrier hCenters
  intro tin S htin hS hEnd
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
  let Vn := ClusterVarianceDynamics.exteriorField ε ν un
  let O := fun s => τ*SourceActionRotationC0.rotation τ d (μ n) (time tin τ s)
  intro hChart
  have hPoint (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) :
      eLpNorm (fun y => spatialJacobian (Function.uncurry Vn) (s,y)) ⊤
        ((volume : Measure Plane).restrict
          (SourceExteriorNormIdentification.neighborhood (2*r) (centers ν) s)) < ⊤ ∧
      |O s| ≤ 2 ∧
      SourceExteriorNormIdentification.spatialNorm (2*r) (centers ν) Vn s ≤ 64*(Scales.h L)^2 ∧
      SourceRotationBudget.instantaneous r ν Vn O s ≤ 2+64*(Scales.h L)^2 := by
    have hNorm := hSpatial tin S htin hS hEnd s hs
    have ht : time tin τ s ∈ Icc (0 : ℝ) T := by
      dsimp only [time]
      exact ⟨add_nonneg htin (mul_nonneg hτ.le hs.1),
        by linarith only [mul_le_mul_of_nonneg_left hs.2 hτ.le,hEnd]⟩
    obtain ⟨A,U,V,θ,ξ,hA,hU,hV,hchart⟩ := hChart s hs
    have hRotation := SourceNormalizedRotationBound.at_time hd hτ hflow (htr n hnN) (hTop n hnN)
      ht (fun _ => Z (time tin τ s)+(Scales.R L n : Plane)) (fun _ => δ*Scales.R L n)
      (hcarrier _ ht n hnN) A U V θ ξ hA hU hV hchart
    refine ⟨hNorm.1,hRotation.2.2,hNorm.2.2.2.1,?_⟩
    exact add_le_add hRotation.2.2 hNorm.2.2.2.1
  have hBound : BddAbove (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0 : ℝ) S) := by
    refine ⟨2+64*(Scales.h L)^2,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact (hPoint s hs).2.2.2
  refine ⟨hPoint,hBound,?_⟩
  apply csSup_le (show (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0 : ℝ) S).Nonempty from
    ⟨_,0,⟨le_rfl,hS⟩,rfl⟩)
  rintro _ ⟨s,hs,rfl⟩
  exact (hPoint s hs).2.2.2

end EulerLean.Patch.HierarchySourceInstantaneousBudgetC1
