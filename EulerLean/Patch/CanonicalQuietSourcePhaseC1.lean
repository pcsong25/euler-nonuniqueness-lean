import EulerLean.Patch.CanonicalSourceCommonPhaseC1
import EulerLean.Patch.SourceCommonPhaseReconstruction
import EulerLean.Patch.SourceQuietChartPaths

/-!
# The original quiet source has one exact AC chart phase

Source PDF12,46--47,69. The same original transported four densities give
both first moments, normalized raw centroids and genuine closed AC/interior
C1 axes. The literal initial quiet chart has A=1,V=0,commonphase0,offset0;
U may be nonzero. Its actual principal anchor is proved to be exactlyZERO.

One actual phase retains closed AC/C0, interior C1, BOTH labeled polar
identities and its true angular jet. Positive-C source-box geometry and
these actual polars reconstruct the FULL original inverseTuple at EVERY
closed time, with literal actual A/U/V and midpoint offset. Actual A/U/V
AC follows from the same axes, without supplying coordinate regularity.

The source box is honest stopped geometry; no future geometry or nonexit
is inferred. No phase/jet/orbit/factory is supplied or retuned. Original
physical time tin+tau*s and fixed spatial axes remain unchanged. This
per-curve result claims no joint parameter lift, prescribed rigid frequency,
relative estimate, positive crossing or staged Euler construction.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalQuietSourcePhaseC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open Vortex SourceCommonPhasePaths FullChartSmooth
open scoped ENNReal Topology

theorem source_data {T d τ S : ℝ} (hT : 0 < T) (hd : 0 < d) (hτ : 0 < τ)
    (hS : 0 < S) {tin : ℝ} (htin : 0 ≤ tin) (hEnd : tin+τ*S ≤ T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : Fin 4→ℝ→Plane→ℝ) (μ₀ : Fin 4→Plane→ℝ)
    (htr : ∀j,Flow.ExactTransportOn T (μ j) (μ₀ j) X)
    (h1 : ∀j,MemLp (μ₀ j) 1 volume) (hTop : ∀j,MemLp (μ₀ j) ⊤ volume)
    (hc : ∀j,HasCompactSupport (μ₀ j))
    (hμ : ∀j,AEStronglyMeasurable (Function.uncurry (μ j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) :
    let y:=fun s j=>CorrectedEnergyStatic.center
      (CanonicalSpatialRescaling.density d 1 (μ j (time tin τ s)))
    let γ:=fun s=>CenteredChart.axesCLM (y s)
    ∀u₀:ℝ,|u₀|≤1/16 → γ 0=inverseTuple ((1,u₀,0),(0,0)) →
    (∀s∈Icc (0:ℝ) S,γ s∈SourceQuietChartClosure.sourceBox) →
    let A:=fun s=>Intrinsic.A (γ s).1.1 (γ s).1.2
    let U:=fun s=>ActualSaddle.U (γ s).1.1 (γ s).1.2
    let V:=fun s=>ActualSaddle.V (γ s).1.1 (γ s).1.2
    let ξ:=fun s=>(γ s).2
    (∀s∈Icc (0:ℝ) S,∀j,
      Integrable (fun x:Plane=>μ j (time tin τ s) x • x) volume ∧
      Integrable (fun x:Plane=>CanonicalSpatialRescaling.density d 1
        (μ j (time tin τ s)) x • x) volume ∧ y s j=d⁻¹ • centroid (μ j) (time tin τ s)) ∧
    AbsolutelyContinuousOnInterval γ 0 S ∧ ContDiffOn ℝ 1 γ (Ioo 0 S) ∧
    ∃θ:ℝ→ℝ,AbsolutelyContinuousOnInterval θ 0 S ∧ ContinuousOn θ (Icc 0 S) ∧
      θ 0=0 ∧ ContDiffOn ℝ 1 θ (Ioo 0 S) ∧
      (∀s∈Icc (0:ℝ) S,
        (γ s).1.1=(‖(γ s).1.1‖:ℂ)*Reconstruction.phase (θ s+relativePhase (γ s).1/2) ∧
        (γ s).1.2=(‖(γ s).1.2‖:ℂ)*Reconstruction.phase (θ s-relativePhase (γ s).1/2)) ∧
      (∀s∈Icc (0:ℝ) S,γ s=inverseTuple ((A s,U s,V s),(θ s,ξ s))) ∧
      (∀s∈Ioo (0:ℝ) S,HasDerivAt θ
        (((deriv (fun u=>(γ u).1.1) s/(γ s).1.1).im+
          (deriv (fun u=>(γ u).1.2) s/(γ s).1.2).im)/2) s) ∧
      AbsolutelyContinuousOnInterval A 0 S ∧ AbsolutelyContinuousOnInterval U 0 S ∧
        AbsolutelyContinuousOnInterval V 0 S := by
  dsimp only
  let y:=fun s j=>CorrectedEnergyStatic.center
    (CanonicalSpatialRescaling.density d 1 (μ j (time tin τ s)))
  let γ:=fun s=>CenteredChart.axesCLM (y s)
  intro u₀ hu₀ hInit hBox
  change γ 0=inverseTuple ((1,u₀,0),(0,0)) at hInit
  let A:=fun s=>Intrinsic.A (γ s).1.1 (γ s).1.2
  let U:=fun s=>ActualSaddle.U (γ s).1.1 (γ s).1.2
  let V:=fun s=>ActualSaddle.V (γ s).1.1 (γ s).1.2
  let ξ:=fun s=>(γ s).2
  obtain ⟨hMom,hAC,hD,θ,hθAC,hθC,hθ0,hθD,hPolar,hJet⟩ :=
    CanonicalSourceCommonPhaseC1.source_data hT hd hτ hS htin hEnd hflow hΩtr hΩ1 hΩTop
      μ μ₀ htr h1 hTop hc hμ hBox
  have hZero : Complex.arg (γ 0).1.1-relativePhase (γ 0).1/2=0 := by
    rw [hInit]
    exact SourceCommonPhaseReconstruction.quiet_anchor (by norm_num : (0:ℝ)<1) hu₀ (by norm_num)
  have hChart (s:ℝ) (hs:s∈Icc (0:ℝ) S) : γ s=inverseTuple ((A s,U s,V s),(θ s,ξ s)) := by
    obtain ⟨a,ha⟩:=SourceQuietChartClosure.physical_anchor (hBox s hs)
    exact (SourceCommonPhaseReconstruction.inverseTuple_of_polars (θ s) ha.1 ha.2.1
      (hPolar s hs).1 (hPolar s hs).2).symm
  have hCaps (s:ℝ) (hs:s∈Icc (0:ℝ) S) :
      |A s-1|≤1/16 ∧ |U s|≤1/16 ∧ |V s|≤1/16 := by
    obtain ⟨hUEq,hVEq,hA,hU,hV,_,_⟩:=SourceQuietChartPaths.coordinates (hBox s hs)
    exact ⟨hA,by rwa [hUEq] at hU,by rwa [hVEq] at hV⟩
  have hCoord := SourceShapePathRegularity.coordinates_ac hAC A U V θ ξ
    (fun s hs=>(hCaps s (by simpa only [uIcc_of_le hS.le] using hs)).1)
    (fun s hs=>(hCaps s (by simpa only [uIcc_of_le hS.le] using hs)).2.1)
    (fun s hs=>(hCaps s (by simpa only [uIcc_of_le hS.le] using hs)).2.2)
    (fun s hs=>hChart s (by simpa only [uIcc_of_le hS.le] using hs))
  exact ⟨hMom,hAC,hD,θ,hθAC,hθC,hθ0.trans hZero,hθD,hPolar,hChart,hJet,hCoord⟩

end EulerLean.Patch.CanonicalQuietSourcePhaseC1
