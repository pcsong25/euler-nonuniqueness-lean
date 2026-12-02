import EulerLean.Patch.HierarchyOutgoingRemoteRegionC1
import EulerLean.Patch.CanonicalOutgoingPairGrowthUnderBudgetsC1

/-!
# Actual hierarchy outgoing pair growth under remaining provisional guards

Source PDF41--42, the conditional bootstrap estimate behind (5.7).
ONE comparison constant depends only on K/ap/c/V BEFORE q,L,n,N, the
original flow, reference, clock and query data. Genuine current transport
and a local AC first-contact argument derive the WHOLE convex remote
region containing ALL doubled observer balls and the actual c_ext.
The actual sharp remote caps and Md=320*tau_n*h^beta are derived there;
physical stage containment proves Md*S<=1, not a normalized-time reset.

Pair annuli/linear separation, OPEN core carriers, an actual normalized
variance allowance and initial matching remain explicit PROVISIONAL
guards. No remote region, derivative/cap, Md budget, pair differential
law or growth conclusion is supplied. This does not close concentration,
initial matching, stopped geometry or unconditional Lemma5.3.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyOutgoingPairGrowthC1
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField
open SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem exists_constant (K ap c V:ℝ) (hK:16≤K) (hap:0<ap) (hapmax:ap≤1/2)
    (hcGap:0<c) (hV:0≤V) :
    ∃Cstar:ℝ,1≤Cstar ∧
    ∀{T q L δ tin S:ℝ} (_hT:0<T) (_hT1:T≤1)
    (_hq:3≤q) (_hL:Real.log 8≤L) (_hScale:Real.log 2≤3*Scales.alpha q*L)
    (_hδ:0<δ) (_hδmax:δ≤1/64) (_hSmall:136*Scales.h L^Scales.beta q<δ)
    {n N:ℕ} (_hnN:n≤N) (_hS:0≤S) (_htin:0≤tin)
    (_hEnd:tin+Scales.tau q L n*S≤T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (_hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (_hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1:MemLp Ω₀ 1 volume) (_hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (_htr:∀k≤N,∀j,Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (_hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N strength μ₀)
    (_h1:∀k≤N,∀j,MemLp (μ₀ k j) 1 volume)
    (_hTop:∀k≤N,∀j,MemLp (μ₀ k j) ⊤ volume)
    (_hpos:∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),0≤μ₀ k j x)
    (_hmass:∀k≤N,∀j,(∫x:Plane,μ₀ k j x)=1)
    (_hc:∀j,HasCompactSupport (μ₀ n j))
    (_hμ:∀j,AEStronglyMeasurable (Function.uncurry (μ n j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (_hcarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L k:Plane))
        (δ*Scales.R L k)→μ k j t x=0)
    {a:ℝ} (_ha:a<0) (u:ℝ→VortexState)
    (_hu:∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)
    (_hA₀:Intrinsic.A (u 0).1 (u 0).2=1) (_hV₀:ActualSaddle.V (u 0).1 (u 0).2=0)
    (_hU₀:0<ActualSaddle.U (u 0).1 (u 0).2) (_hC₀:0<Intrinsic.C (u 0).1 (u 0).2)
    (_hR₀:Intrinsic.R (u 0).1 (u 0).2=8*K^2)
    (_hDir:OutgoingAsymptotics.outDirection u=1) (qrot:Circle)
    (r D:ℝ→ℝ)
    (_hCore:∀s∈Icc (0:ℝ) S,2*(Scales.d q L n*r s)≤δ*Scales.R L n)
    (_hSizes:∀s∈Ioo (0:ℝ) S,0<r s ∧ r s≤ap/8 ∧ 4≤D s ∧ D s≤(K+s)/2)
    (_hPair:∀s∈Ioo (0:ℝ) S,
      let ν:=SourceNormalizationExteriorC1.components tin (Scales.tau q L n) (Scales.d q L n) (μ n)
      let y:=fun v i=>TransportMoment.centroid (ν i) v
      (ap≤‖GeneralPairs.d₁ (y s)‖ ∧ ‖GeneralPairs.d₁ (y s)‖≤2) ∧
      (ap≤‖GeneralPairs.d₂ (y s)‖ ∧ ‖GeneralPairs.d₂ (y s)‖≤2) ∧ D s≤‖GeneralPairs.q (y s)‖)
    (_hCarrier:∀s∈Ioo (0:ℝ) S,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (TransportMoment.centroid (μ n i) (time tin (Scales.tau q L n) s))
        (Scales.d q L n*r s)→μ n i (time tin (Scales.tau q L n) s) x=0),
    ∀(E:ℝ),0≤E→E≤1→
    let τ:=Scales.tau q L n
    let d:=Scales.d q L n
    let Md:=HierarchyRemoteClockCapsC1.clockCap q L n
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let y:=fun s i=>TransportMoment.centroid (ν i) s
    let c_:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin
    let z:=SourceArcCenteredReference.reference qrot u
    let δd₁:=fun s=>GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (z s)
    let δd₂:=fun s=>GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (z s)
    let δm₁:=fun s=>GeneralPairs.m₁ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₁ (z s)
    let δm₂:=fun s=>GeneralPairs.m₂ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₂ (z s)
    let Ev:=fun s=>‖δd₁ s‖+‖δd₂ s‖
    let Em:=fun s=>‖δm₁ s‖+‖δm₂ s‖
    (∀s∈Ioo (0:ℝ) S,c*(K+s)≤D s ∧ (∑i,CorrectedEnergyStatic.variance (ν i s))≤V*E)→
    Ev 0≤E→(0≤Em 0 ∧ Em 0≤E)→
    0<Md ∧ Md*S≤1 ∧
    (∀s∈Icc (0:ℝ) S,∀i,
      Integrable (fun x:Plane=>μ n i (time tin τ s) x • x) volume ∧
      Integrable (fun x:Plane=>ν i s x • x) volume ∧
      y s i=d⁻¹ • TransportMoment.centroid (μ n i) (time tin τ s)) ∧
    (∀f∈({δd₁,δd₂,δm₁,δm₂}:Set (ℝ→Plane)),
      AbsolutelyContinuousOnInterval f 0 S ∧
      ∀s∈Ioo (0:ℝ) S,HasDerivAt f (deriv f s) s) ∧
    AbsolutelyContinuousOnInterval Ev 0 S ∧ AbsolutelyContinuousOnInterval Em 0 S ∧
    (∀s:ℝ,0≤Ev s ∧ 0≤Em s) ∧
    ∀s∈Icc (0:ℝ) S,
      Ev s≤Cstar*(E+Md*s) ∧ Em s≤Cstar*(E*(1+s)+Md*(s+s^2)) := by
  obtain ⟨Cstar,hCstar,hGrowth⟩:=CanonicalOutgoingPairGrowthUnderBudgetsC1.exists_constant
    K ap c V hK hap hapmax hcGap hV
  refine ⟨Cstar,hCstar,?_⟩
  intro T q L δ tin S hT hT1 hq hL hScale hδ hδmax hSmall n N hnN hS htin hEnd
    Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ hcarrier
    a ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot r D hCore hSizes hPair hCarrier E hE hEmax
  dsimp only
  let τ:=Scales.tau q L n
  let d:=Scales.d q L n
  let Md:=HierarchyRemoteClockCapsC1.clockCap q L n
  let W:=fun s=>Metric.closedBall
    (TransportedCanonicalReference.reference T Ω (tin+τ*s)+(Scales.R L n:Plane)) (2*δ*Scales.R L n)
  have hRemote:=HierarchyOutgoingRemoteRegionC1.source_data hT hT1 hq hL hScale hδ hδmax hSmall hnN
    hS htin hEnd hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ hcarrier r hCore
  have hGeom (s:ℝ) (hs:s∈Ioo (0:ℝ) S):=
    hRemote.2.2.2.2 s (Ioo_subset_Icc_self hs)
  have hResult:=hGrowth hT (Scales.d_pos q L n) (Scales.Gamma_pos q L n) rfl hS htin hEnd
    hflow hΩtr hΩ1 hΩTop (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hTop n hnN) hc hμ
    (hpos n hnN) (hmass n hnN) ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot r D
    (fun _=>HierarchyRemoteClockCapsC1.gradientCap q L)
    (fun _=>HierarchyRemoteClockCapsC1.hessianCap q L n) hSizes hPair hCarrier W
    (fun s hs=>(hGeom s hs).2.1) (fun s hs=>(hGeom s hs).2.2.1)
    (fun s hs=>(hGeom s hs).2.2.2.1)
    (fun s hs x hx=>((hGeom s hs).2.2.2.2 x hx).1)
    (fun s hs x hx=>((hGeom s hs).2.2.2.2 x hx).2.2.2.1)
    (fun s hs x hx=>((hGeom s hs).2.2.2.2 x hx).2.2.2.2.1)
    E Md hE hEmax hRemote.1.le hRemote.2.1
  intro hBudgets hX₀ hY₀
  refine ⟨hRemote.1,hRemote.2.1,?_⟩
  exact hResult (fun s hs=>⟨(hBudgets s hs).1,(hBudgets s hs).2,hRemote.2.2.1,hRemote.2.2.2.1⟩) hX₀ hY₀

end EulerLean.Patch.HierarchyOutgoingPairGrowthC1
