import EulerLean.Patch.HierarchySourceBoxImpulseGrowthC1
import EulerLean.Euler.IntervalFlowRestriction

/-!
# Actual source-box impulse growth on an original-time prefix

Printed43--44. The original total/tag maps and densities remain on [0,T].
Only genuine macro carriers, d-cores and pointwise actual source charts
are required on [0,S], where S may be zero. Original impulse dynamics
supply the actual initial weighted integral and physical-zero FTC.
For S>0 genuine flow/transport/product-ASM restriction feeds the existing
source-box estimate. The zero prefix uses the true original endpoint.
No initial-zero, incoming growth/rate certificate, phase path, new scale,
flow/density restart or geometry beyond the prefix is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceBoxImpulsePrefixGrowthC1
open Set Filter MeasureTheory Euler TransportMoment CorrectedEnergyStatic Vortex FullChartSmooth
open ConfigurationField CanonicalSpatialRescaling
open scoped ENNReal Topology

theorem bound {T S q L δ:ℝ} (hT:0<T) (hS:0≤S) (hST:S≤T) (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64) {n N:ℕ} (hnN:n+1≤N)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun s=>canonicalVelocity (Ω s)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀j≤N,∀i,Flow.ExactTransportOn T (μ j i) (μ₀ j i) X)
    (hInit:Ω₀=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1:∀j≤N,∀i,MemLp (μ₀ j i) 1 volume)
    (hTop:∀j≤N,∀i,MemLp (μ₀ j i) ⊤ volume)
    (hpos:∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ j i x)
    (hmass:∀j≤N,∀i,(∫x:Plane,μ₀ j i x)=1)
    (hCS:∀i,HasCompactSupport (μ₀ (n+1) i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ (n+1) i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (Z:ℝ→Plane)
    (hcarrier:∀t∈Icc (0:ℝ) S,∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t x=0)
    (hCore:∀t∈Icc (0:ℝ) S,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (center (μ (n+1) i t)) (Scales.d q L (n+1))→μ (n+1) i t x=0)
    (hChart:∀t∈Icc (0:ℝ) S,∃p:Parameters,p.1∈smallSaddleBox ∧ ‖p.2.2‖≤1/16 ∧
      CenteredChart.axesCLM
        (fun i=>center (density (Scales.d q L (n+1)) 1 (μ (n+1) i t)))=inverseTuple p):
    let Γ:=Scales.Gamma q L (n+1)
    let d:=Scales.d q L (n+1)
    let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ (n+1))
    let I:=centroid ω
    let H:=256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
    let M1:=64*Scales.h L^Scales.beta q
    let F0:=52*H*Γ*d^2
    Integrable (fun x:Plane=>ω 0 x • x) volume ∧
      ∀t∈Icc (0:ℝ) S,‖I t‖≤(‖I 0‖+F0*t)*Real.exp (M1*t):=by
  dsimp only
  let Γ:=Scales.Gamma q L (n+1)
  let d:=Scales.d q L (n+1)
  let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ (n+1))
  let F:=fun t=>HierarchyExteriorFiniteGradient.field q L N (n+1) strength (fun j i=>μ j i t)
  let I:=centroid ω
  let H:=256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
  let M1:=64*Scales.h L^Scales.beta q
  let F0:=52*H*Γ*d^2
  obtain ⟨_,_,_,_,_,hCurrent,_,hFTC⟩:=
    HierarchySignedImpulseDynamicsC1.at_index hT hnN hflow hΩtr hΩ1 hΩTop
      μ μ₀ htr hInit h1 hTop hCS hμ
  have hI0:Integrable (fun x:Plane=>ω 0 x • x) volume:=
    (hCurrent 0 ⟨le_rfl,hT.le⟩).2.1
  refine ⟨hI0,?_⟩
  change ∀t∈Icc (0:ℝ) S,‖I t‖≤(‖I 0‖+F0*t)*Real.exp (M1*t)
  by_cases hSp:0<S
  · have hFlowS:=hflow.restrict hS hST
    have hTrS (j:ℕ) (hj:j≤N) (i:Fin 4):Flow.ExactTransportOn S (μ j i) (μ₀ j i) X:=
      (htr j hj i).restrict hST
    have hMuS (i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ (n+1) i))
        (((volume:Measure ℝ).restrict (Icc 0 S)).prod (volume:Measure Plane)):=
      IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hμ i) hST
    obtain ⟨_,_,_,_,_,_,_,_,hGrowth⟩:=HierarchySourceBoxImpulseGrowthC1.bound
      hSp hq hL hScale hδ hδmax hnN hFlowS (hΩtr.restrict hST) hΩ1 hΩTop
      μ μ₀ hTrS hInit h1 hTop hpos hmass hCS hMuS Z hcarrier hCore hChart
    exact hGrowth
  · have hS0:S=0:=le_antisymm (le_of_not_gt hSp) hS
    intro t ht
    have ht0:t=0:=le_antisymm (ht.2.trans_eq hS0) ht.1
    have hOriginal:=hFTC t ⟨ht.1,ht.2.trans hST⟩
    change I t=I 0+∫s in 0..t,centroidRate ω F s at hOriginal
    have hEndpoint:I t=I 0:=by
      rw [hOriginal,ht0]
      simp only [intervalIntegral.integral_same,add_zero]
    calc
      ‖I t‖=‖I 0‖:=congrArg norm hEndpoint
      _≤(‖I 0‖+F0*t)*Real.exp (M1*t):=by rw [ht0];simp

end EulerLean.Patch.HierarchySourceBoxImpulsePrefixGrowthC1
