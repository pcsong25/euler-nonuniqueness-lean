import EulerLean.Patch.HierarchyNormalizedRemotePhaseSplitC1
import EulerLean.Vortex.SourcePhaseProjection
import EulerLean.Vortex.SourceShapeProjection

/-! Exact original-transport lower/upper split for ALL coordinate projections.
The old canonical kernel rows and normalization precede every query. The
three-coordinate functional is angle-free, with the original physical clock,
tau/d factor, inclusive cutoff and frozen query translation. Source53–54. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNormalizedRemoteShapeSplitC1
open Set MeasureTheory Euler SourceNormalizationJetsC1
open Vortex FullChartSmooth HierarchyNormalizedRemoteSplit
open scoped ENNReal

/-- Original transport gives all three exact projections at the SAME query mean. -/
theorem normalized_exterior_shape_split (q L : ℝ) {N n : ℕ} (hnN : n ≤ N) (ε : Fin 4 → ℝ)
    {T : ℝ} {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩ : Flow.ExactTransportOn T Ω Ω₀ X)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (tin s : ℝ) (ht : time tin (Scales.tau q L n) s ∈ Icc (0 : ℝ) T) :
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let t:=time tin τ s
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField ε ν un
    (∀k≤N,∀j z,
      Integrable (fun y:Plane=>μ k j t y • kernel (z-y)) volume ∧
      Integrable (fun y:Plane=>(Scales.Gamma q L k*ε j) • (μ k j t y • kernel (z-y))) volume) ∧
    (∀z,Integrable (fun y:Plane=>ClusterVarianceDynamics.clusterVorticity ε ν s y • kernel (z-y)) volume) ∧
    (∀m x:Plane,Vn s (m+x)-Vn s m=
      centered tin τ d (lower q L n ε μ) s m x+centered tin τ d (upper q L N n ε μ) s m x) ∧
    (∀(m:Plane)(θ₀:ℝ)(p:Parameters),
      SourceProjectedExteriorDifference.projected θ₀ p (fun x=>Vn s (m+x))=
        SourceProjectedExteriorDifference.projected θ₀ p (centered tin τ d (lower q L n ε μ) s m)+
        SourceProjectedExteriorDifference.projected θ₀ p (centered tin τ d (upper q L N n ε μ) s m)) ∧
    (∀(m:Plane)(p:Parameters),
      SourcePhaseProjection.projected p (fun x=>Vn s (m+x))=
        SourcePhaseProjection.projected p (centered tin τ d (lower q L n ε μ) s m)+
        SourcePhaseProjection.projected p (centered tin τ d (upper q L N n ε μ) s m)) ∧
    ∀(m:Plane)(p:Parameters),
      SourceShapeProjection.projected p (fun x=>Vn s (m+x))=
        SourceShapeProjection.projected p (centered tin τ d (lower q L n ε μ) s m)+
        SourceShapeProjection.projected p (centered tin τ d (upper q L N n ε μ) s m):=by
  have hGiven:=HierarchyNormalizedRemotePhaseSplitC1.normalized_exterior_phase_split q L hnN ε hflow hΩ μ μ₀ htr hInit h1 hTop tin s ht
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField ε ν un
  refine ⟨hGiven.1,hGiven.2.1,hGiven.2.2.1,hGiven.2.2.2.1,hGiven.2.2.2.2,?_⟩
  intro m p
  calc
    SourceShapeProjection.projected p (fun x=>Vn s (m+x))=
      SourceShapeProjection.projected p (fun x=>Vn s (m+x)-Vn s m):=by
      simpa only [add_zero] using (SourceShapeProjection.projected_center p (fun x=>Vn s (m+x))).symm
    _=SourceShapeProjection.projected p
        (centered tin (Scales.tau q L n) (Scales.d q L n) (lower q L n ε μ) s m+
          centered tin (Scales.tau q L n) (Scales.d q L n) (upper q L N n ε μ) s m):=by
      congr 1
      exact funext (hGiven.2.2.1 m)
    _=_:=SourceShapeProjection.projected_add p _ _

end EulerLean.Patch.HierarchyNormalizedRemoteShapeSplitC1
