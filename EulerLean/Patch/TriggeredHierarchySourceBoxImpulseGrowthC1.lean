import EulerLean.Patch.TriggeredHierarchyFiniteTagDataC1
import EulerLean.Patch.HierarchySourceBoxImpulsePrefixGrowthC1
import EulerLean.Patch.HierarchySignedImpulseNormalizationC1

/-!
# Physical-zero impulse growth for the original triggered tags

Printed43--44,69. The actual triggered family supplies its original
partition/transport and actual zero initial signed impulse internally.
Only honest geometry on the SAME original prefix is supplied. Its full
unit-time maps/densities are unchanged; no quiet history's later estimate
is transferred. Genuine first integrals precede normalized offset use.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchySourceBoxImpulseGrowthC1
open Set Filter MeasureTheory Euler TransportMoment CorrectedEnergyStatic Vortex FullChartSmooth
open ConfigurationField CanonicalSpatialRescaling
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

theorem bound {q L B δ S:ℝ} {N:ℕ} {hq0:1<q} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64)
    (hS:0≤S) (hS1:S≤1) (p:Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he:TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ:ℝ) {n:ℕ} (hnN:n+1≤N)
    (Z:ℝ→Plane)
    (hcarrier:∀t∈Icc (0:ℝ) S,∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j)→
        TriggeredHierarchyFiniteTagDataC1.tag p v e ψ j i t x=0)
    (hCore:∀t∈Icc (0:ℝ) S,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (center (TriggeredHierarchyFiniteTagDataC1.tag p v e ψ (n+1) i t))
        (Scales.d q L (n+1))→TriggeredHierarchyFiniteTagDataC1.tag p v e ψ (n+1) i t x=0)
    (hChart:∀t∈Icc (0:ℝ) S,∃a:FullChartSmooth.Parameters,a.1∈smallSaddleBox ∧ ‖a.2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L (n+1)) 1
        (TriggeredHierarchyFiniteTagDataC1.tag p v e ψ (n+1) i t)))=inverseTuple a):
    let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let Γ:=Scales.Gamma q L (n+1)
    let d:=Scales.d q L (n+1)
    let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ (n+1))
    let I:=TransportMoment.centroid ω
    let H:=256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
    let M:=64*Scales.h L^Scales.beta q
    let ξ:=fun t=>(CenteredChart.axesCLM (fun i=>center (density d 1 (μ (n+1) i t)))).2
    Integrable (fun x:Plane=>ω 0 x • x) volume ∧ I 0=0 ∧
    ∀t∈Icc (0:ℝ) S,
      (∀i,Integrable (fun x:Plane=>μ (n+1) i t x • x) volume ∧
        Integrable (fun y:Plane=>density d 1 (μ (n+1) i t) y • y) volume ∧
        center (density d 1 (μ (n+1) i t))=d⁻¹ •center (μ (n+1) i t)) ∧
      I t=(2*Γ*d) • ξ t ∧
      ‖I t‖≤52*H*Γ*d^2*t*Real.exp (M*t) ∧
      ‖ξ t‖≤26*H*d*t*Real.exp (M*t) :=by
  dsimp only
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let Γ:=Scales.Gamma q L (n+1)
  let d:=Scales.d q L (n+1)
  let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ (n+1))
  let I:=TransportMoment.centroid ω
  let H:=256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
  let M:=64*Scales.h L^Scales.beta q
  let ξ:=fun t=>(CenteredChart.axesCLM (fun i=>center (density d 1 (μ (n+1) i t)))).2
  obtain ⟨hFlow,hTr,hΩ1,hΩTop,hInit,hTags,hProps,hPad⟩:=
    TriggeredHierarchyFiniteTagDataC1.properties p v he ψ
  have hPartition:TriggeredHierarchyInitialData.initial q L B p v ψ=ᵐ[volume]
      HierarchyVelocitySplitting.density q L N strength μ0:=Eventually.of_forall (congrFun hInit)
  have h1 (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ0 j i) 1 volume:=(hProps j hj i).1
  have hTop (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ0 j i) ⊤ volume:=(hProps j hj i).2.1
  have hPos (j:ℕ) (hj:j≤N) (i:Fin 4):∀ᵐx∂(volume:Measure Plane),0≤μ0 j i x:=(hProps j hj i).2.2.1
  have hMass (j:ℕ) (hj:j≤N) (i:Fin 4):(∫x:Plane,μ0 j i x)=1:=(hProps j hj i).2.2.2.1
  have hCS (i:Fin 4):HasCompactSupport (μ0 (n+1) i):=(hProps (n+1) hnN i).2.2.2.2.1
  have hMu (i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ (n+1) i))
      (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane)):=
    (hProps (n+1) hnN i).2.2.2.2.2
  have hPrefix:=HierarchySourceBoxImpulsePrefixGrowthC1.bound zero_lt_one hS hS1 hq hL hScale hδ hδmax hnN
    hFlow hTr hΩ1 hΩTop μ μ0 (fun j _ i=>hTags j i) hPartition h1 hTop hPos hMass hCS hMu
    Z hcarrier hCore hChart
  have hInitial:=TriggeredHierarchyFiniteTagDataC1.initial_impulse p v he ψ (n+1) hnN
  have hZero:I 0=0:=hInitial.2.2
  refine ⟨hPrefix.1,hZero,?_⟩
  intro t ht
  have hBound:‖I t‖≤52*H*Γ*d^2*t*Real.exp (M*t):=by
    have hh:=hPrefix.2 t ht
    change ‖I t‖≤(‖I 0‖+52*H*Γ*d^2*t)*Real.exp (M*t) at hh
    simpa only [hZero,norm_zero,zero_add] using hh
  obtain ⟨hMom,_,_,hRaw,_,hNorm⟩:=HierarchySignedImpulseNormalizationC1.at_time zero_lt_one hnN
    hFlow hTr hΩ1 hΩTop μ μ0 (fun j _ i=>hTags j i) hPartition h1 hTop hCS hMu
    t ⟨ht.1,ht.2.trans hS1⟩
  refine ⟨hMom,hRaw,hBound,?_⟩
  change ‖ξ t‖≤26*H*d*t*Real.exp (M*t)
  change ‖ξ t‖=‖I t‖/(2*Γ*d) at hNorm
  rw [hNorm]
  have hd:0<d:=Scales.d_pos q L (n+1)
  have hΓ:0<Γ:=Scales.Gamma_pos q L (n+1)
  exact (div_le_div_of_nonneg_right hBound (by positivity : (0:ℝ)≤2*Γ*d)).trans_eq
    (by field_simp [hd.ne',hΓ.ne'];ring)

end EulerLean.Patch.TriggeredHierarchySourceBoxImpulseGrowthC1
