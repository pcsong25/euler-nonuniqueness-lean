import EulerLean.Patch.SourceActionRotationC0
import EulerLean.Patch.TransportedClusterCanonicalRegularity

/-!
# Canonical total transport produces actual action and rotation regularity

Source PDF pp.34--35, source action/rotation in (4.7)--(4.9). The SAME
original canonical-total flow and initial L1/L-infinity data first derive
actual velocity continuity, joint measurability and a finite global speed.
The genuine transported first-moment theorem then gives the unchanged
physical action/rotation AC, actual AE reciprocal jet, both derivative L1
facts, and every contained affine-prefix variation bound.

The action is the positive same-sign half-axis norm squared MINUS the
negative one. The honest lower bound A>=1/2 is required on the WHOLE
original slab; no numerical action variation, rotation budget, phase,
centroid jet, supplied velocity bound or future estimate is assumed.
-/

noncomputable section
namespace EulerLean.Patch.CanonicalSourceActionRotationC0
open Set Filter MeasureTheory Euler SourceActionRotationC0
open scoped ENNReal Topology

/-- Actual canonical-total transport supplies all qualitative rotation data. -/
theorem rotation_data {T τ d : ℝ} (hT : 0 < T) (hτ : 0 < τ) (hd : 0 < d)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ}
    {μ : Fin 4 → ℝ → Plane → ℝ} {μ₀ : Fin 4 → Plane → ℝ}
    {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X)
    (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (htr : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hChart : ∀ t ∈ Icc (0 : ℝ) T, (1/2 : ℝ) ≤ action d μ t) :
    AbsolutelyContinuousOnInterval (action d μ) 0 T ∧
      AbsolutelyContinuousOnInterval (rotation τ d μ) 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T, τ*|rotation τ d μ t| ≤ 2) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (rotation τ d μ) (deriv (action d μ) t/(τ*(action d μ t)^2)) t ∧
        |deriv (rotation τ d μ) t| ≤ (4/τ)*|deriv (action d μ) t|) ∧
      Integrable (fun t => |deriv (action d μ) t|) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable (fun t => |deriv (rotation τ d μ) t|) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      ∀ tin S : ℝ, 0 ≤ tin → 0 ≤ S → tin+τ*S ≤ T →
        (∀ s ∈ Icc (0 : ℝ) S, τ*rotation τ d μ (SourceNormalizationJetsC1.time tin τ s) =
          -(action d μ (SourceNormalizationJetsC1.time tin τ s))⁻¹ ∧
          |τ*rotation τ d μ (SourceNormalizationJetsC1.time tin τ s)| ≤ 2) ∧
        AbsolutelyContinuousOnInterval (fun s => τ*rotation τ d μ (SourceNormalizationJetsC1.time tin τ s)) 0 S ∧
        Integrable (fun s => |deriv (fun z => τ*rotation τ d μ (SourceNormalizationJetsC1.time tin τ z)) s|)
          ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
        (∫ s in 0..S,|deriv (fun z => τ*rotation τ d μ (SourceNormalizationJetsC1.time tin τ z)) s|) ≤
          4*(∫ t in tin..tin+τ*S,|deriv (action d μ) t|) := by
  have hTotal := TransportedClusterCanonicalRegularity.source_field_inputs (ι := Unit) hT.le
    (fun _ => 1) (μ := fun _ => Ω) (μ₀ := fun _ => Ω₀) hflow
    (fun _ => hΩtr) (fun _ => hΩ1) (fun _ => hΩTop)
  have he : ClusterVarianceDynamics.clusterVorticity
      (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => Ω) = Ω := by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity, ClusterEnergy.vorticity]
  rw [he] at hTotal
  obtain ⟨huC, U, hU, _, _, _, _, _, hspeed, _⟩ := hTotal
  have huASM : AEStronglyMeasurable
      (Function.uncurry (fun t => canonicalVelocity (Ω t)))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [← Measure.prod_restrict, Measure.restrict_univ, Function.uncurry] using!
      huC.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  exact SourceActionRotationC0.rotation_data hT hτ hd hflow htr h1 hc hμ huASM hU hspeed hChart

end EulerLean.Patch.CanonicalSourceActionRotationC0
