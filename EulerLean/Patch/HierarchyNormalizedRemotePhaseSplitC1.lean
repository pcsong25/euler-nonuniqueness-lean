import EulerLean.Patch.HierarchyNormalizedRemoteSplit
import EulerLean.Vortex.SourcePhaseProjection

/-! Exact actual lower/upper phase split, source47,53--54.
ONE old actual split supplies genuine original signed kernel integrability and
normalization BEFORE angular projection. The query mean is a FROZEN spatial
translation, with original tau/d and inclusive OWN cutoff; no phase path,
field law, jet, common window or relative estimate is an input. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNormalizedRemotePhaseSplitC1
open Set MeasureTheory Euler SourceNormalizationJetsC1
open Vortex FullChartSmooth HierarchyNormalizedRemoteSplit
open scoped ENNReal

private theorem phase_add (p:Parameters) (H K:Plane→Plane):
    SourcePhaseProjection.projected p (H+K)=
      SourcePhaseProjection.projected p H+SourcePhaseProjection.projected p K:=by
  unfold SourcePhaseProjection.projected
  rw [show (fun i=>(H+K) (inverseConfiguration p i))=
      (fun i=>H (inverseConfiguration p i))+(fun i=>K (inverseConfiguration p i)) from rfl,
    map_add,SourcePhaseProjection.angular_add]

private theorem phase_center (p:Parameters) (H:Plane→Plane):
    SourcePhaseProjection.projected p (fun x=>H x-H 0)=SourcePhaseProjection.projected p H:=by
  have hConst:CenteredChart.axesCLM (fun _:Fin 4=>H 0)=0:=by
    change (((H 0-H 0)/(2:Plane),(H 0-H 0)/(2:Plane)),(H 0+H 0-H 0-H 0)/(2:Plane))=0
    simp
  unfold SourcePhaseProjection.projected
  rw [show (fun i=>H (inverseConfiguration p i)-H 0)=
      (fun i=>H (inverseConfiguration p i))-(fun _=>H 0) from rfl,map_sub,hConst,sub_zero]

/-- Original transport gives BOTH exact projections at the same frozen query mean. -/
theorem normalized_exterior_phase_split (q L : ℝ) {N n : ℕ} (hnN : n ≤ N) (ε : Fin 4 → ℝ)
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
    ∀(m:Plane)(p:Parameters),
      SourcePhaseProjection.projected p (fun x=>Vn s (m+x))=
        SourcePhaseProjection.projected p (centered tin τ d (lower q L n ε μ) s m)+
        SourcePhaseProjection.projected p (centered tin τ d (upper q L N n ε μ) s m):=by
  have hGiven:=normalized_exterior_split q L hnN ε hflow hΩ μ μ₀ htr hInit h1 hTop tin s ht
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField ε ν un
  refine ⟨hGiven.1,hGiven.2.1,hGiven.2.2.1,hGiven.2.2.2,?_⟩
  intro m p
  calc
    SourcePhaseProjection.projected p (fun x=>Vn s (m+x))=
      SourcePhaseProjection.projected p (fun x=>Vn s (m+x)-Vn s m):=by
      simpa only [add_zero] using (phase_center p (fun x=>Vn s (m+x))).symm
    _=SourcePhaseProjection.projected p
        (centered tin (Scales.tau q L n) (Scales.d q L n) (lower q L n ε μ) s m+
          centered tin (Scales.tau q L n) (Scales.d q L n) (upper q L N n ε μ) s m):=by
      congr 1
      exact funext (hGiven.2.2.1 m)
    _=_:=phase_add p _ _

end EulerLean.Patch.HierarchyNormalizedRemotePhaseSplitC1
