import EulerLean.Patch.SourceSeparatedBootstrap
import Batteries.Tactic.OpenPrivate
import EulerLean.Patch.BootstrapNormalizedPairGeometry

/-! The true raw pair factory from exactly the source orbital facts used.
The factory proof body is retained from SourceSeparatedBootstrap;
its source-named private quantity helper is reused without parent edits,
with the unused SelectedSourceData forcing/moment tail removed through
BootstrapNormalizedPairGeometry. No orbit is reselected. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapNormalizedPairFactory
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open scoped ENNReal Topology

open private pair_quantity from EulerLean.Patch.SourceSeparatedBootstrap

/-- The raw canonical pair supplier produces its entire true stage before
physical concentration and the signed cone are extracted. A fixed selected
isolated reference is retained, never reselected at a query or a cutoff. -/
theorem exists_pair_constants {q ε₀ rn ap c : ℝ} (hq : 3 ≤ q)
    (hε : 0 < ε₀) (hεmax : ε₀ ≤ 1/8) (hrn : 0 < rn) (hap : 0 < ap)
    (hapmax : ap ≤ 1/2) (hrnmax : rn ≤ ap/64) (hc : 0 < c) (hcmax : c ≤ 1/4) :
    ∃ Kmin ≥ (1024:ℝ), ∃ δPair : ℝ, 0 < δPair ∧ δPair ≤ 1 ∧
    ∀ Cinit : ℝ, 0 ≤ Cinit →
    ∃ Rpair > 0, Rpair < 3*rn/4 ∧ Rpair ≤ (ap/2)/32 ∧
    ∃ ηPair > 0, ηPair < 1 ∧ ηPair < Rpair ∧ ∃ Cpair ≥ 1,
    ∀ K ≥ Kmin, ∃ Cgrow ≥ 1, ∃ target > 0,
    ∀ Lbase : ℝ, ∃ L₀ ≥ Lbase, ∀ L ≥ L₀,
    ∀ {T δ s ellCenter ell02 ell13 S:ℝ} {n N:ℕ}
    (_hT:0<T) (_hT1:T≤1) (_hL:Real.log 8≤L)
    (_hScale:Real.log 2≤3*Scales.alpha q*L) (_hδ:0<δ) (_hδmax:δ≤1/64) (_hSmall:136*Scales.h L^Scales.beta q<δ)
    (_hmargin:3*(Scales.d q L n*rn)+s<ellCenter)
    (_hnN:n≤N) (_hrmax:3*(Scales.d q L n*rn)≤δ*Scales.R L n)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (_hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (_hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1:MemLp Ω₀ 1 volume) (_hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (_htr:∀k≤N,∀j,Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (_hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N Vortex.ConfigurationField.strength μ₀)
    (_h1:∀k≤N,∀j,MemLp (μ₀ k j) 1 volume)
    (_hTop:∀k≤N,∀j,MemLp (μ₀ k j) ⊤ volume)
    (_hpos:∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),0≤μ₀ k j y)
    (_hmass:∀k≤N,∀j,(∫y:Plane,μ₀ k j y)=1)
    (_hCS:∀k≤N,∀j,HasCompactSupport (μ₀ k j))
    (_hμ:∀k≤N,∀j,AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (_hcarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j t y=0)
    (_hPoint:∀t∈Ioo (0:ℝ) T,
      c*Scales.d q L n≤‖centroid (μ n 0) t-centroid (μ n 2) t‖ ∧
      c*Scales.d q L n≤‖centroid (μ n 1) t-centroid (μ n 3) t‖)
    (_hPatch02:∀t∈Ioo (0:ℝ) T,∀i∈({0,2}:Finset (Fin 4)),∀j∈({1,3}:Finset (Fin 4)),
      ∀ᵐy∂(volume:Measure Plane),μ n j t y≠0→c*Scales.d q L n≤‖centroid (μ n i) t-y‖)
    (_hPatch13:∀t∈Ioo (0:ℝ) T,∀i∈({1,3}:Finset (Fin 4)),∀j∈({0,2}:Finset (Fin 4)),
      ∀ᵐy∂(volume:Measure Plane),μ n j t y≠0→c*Scales.d q L n≤‖centroid (μ n i) t-y‖)
    (_hSameRemote:∀t∈Ioo (0:ℝ) T,∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐy∂(volume:Measure Plane),μ k l t y≠0→∀j∈Finset.univ.erase l,
        ∀ᵐz∂(volume:Measure Plane),μ k j t z≠0→c*Scales.d q L k≤‖y-z‖)
    (_hlocal:∀t∈Icc (0:ℝ) T,∀j:Fin 4,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n j) t) s→μ n j t y=0)
    (_hsep:∀t∈Icc (0:ℝ) T,∀i∈({0,2}:Finset (Fin 4)),∀j∈({1,3}:Finset (Fin 4)),
      ellCenter≤‖centroid (μ n i) t-centroid (μ n j) t‖)
    (tin:ℝ) (_htin:0≤tin) (_hS:0<S) (_hEnd:tin+Scales.tau q L n*S≤T)
    (_hell02:0<ell02) (_hell13:0<ell13)
    (_hPair02:∀t∈Icc (0:ℝ) T,ell02≤‖centroid (μ n 0) t-centroid (μ n 2) t‖)
    (_hPair13:∀t∈Icc (0:ℝ) T,ell13≤‖centroid (μ n 1) t-centroid (μ n 3) t‖)
    (_hMargin:2*Scales.d q L n≤δ*Scales.R L n)
    (b₀:Fin 4→Plane)
    (_hDisk:∀i,μ₀ n i=ᵐ[volume]fun x=>DiskDensity.density (Scales.a q L n) (x-b₀ i))
    (_hEntry:∀i:Fin 4,variance (μ n i tin)+(Scales.d q L n)^2*
      deficit (Scales.a q L n) (μ n i tin)≤Cinit*(Scales.a q L n)^2)
    (_hEntry24:∀i:Fin 4,(∫x:Plane,μ n i tin x*‖x-centroid (μ n i) tin‖^24)≤
      Cinit*(Scales.d q L n)^24*(Scales.eta q L n*(1+tin/Scales.tau q L n))^8)
    (_hEntrySupport:∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centroid (μ n i) tin)
        (Scales.d q L n*(Cinit*SupportScale.polynomialRadius (Scales.eta q L n) (tin/Scales.tau q L n)))→
      μ n i tin x=0)
    {a:ℝ} (_ha:a<0) (u:ℝ→VortexState)
    (_hSource:BootstrapOutgoingPairReference.NormalizedOrbit K a u)
    (qrot:Circle) (E:ℝ) (_hEtaE:(Scales.eta q L n)^2≤E) (_hTarget:E≤target),
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let η:=Scales.eta q L n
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
    Ev 0≤E→Em 0≤E→
    MatchedTriggeredOutgoingImpulse.OutgoingStageData q L T tin S rn ap Rpair Cpair Cgrow K E N n Ω μ u qrot ∧
    (∀ σ ∈ Icc (0:ℝ) S, ∀ i, BootstrapPatchQuantity.quantity d η
      ((tin+τ*σ)/τ) (μ n i (tin+τ*σ)) ≤ Cpair) ∧
    let e := rotation qrot (OutgoingAsymptotics.outDirection u)
    let b := fun t i => center (μ n i t)
    ∀ t ∈ Icc tin (tin+τ*S),
      let len := K*d+Scales.Gamma q L n/d*(t-tin)
      ‖e‖=1 ∧ ‖GeneralPairs.d₁ (b t)-GeneralPairs.d₁ (b tin)‖≤ε₀/2*d ∧
      ‖GeneralPairs.d₂ (b t)-GeneralPairs.d₂ (b tin)‖≤ε₀/2*d ∧
      3/8*len ≤ inner ℝ (GeneralPairs.q (b t)) e ∧ ‖GeneralPairs.q (b t)‖≤7*len ∧
      |inner ℝ (GeneralPairs.q (b t)) (perp e)|≤ε₀/2* inner ℝ (GeneralPairs.q (b t)) e := by
  obtain ⟨Kgeo,hKgeo,hGeometry⟩ := BootstrapNormalizedPairGeometry.exists_geometry_threshold hq hε hεmax
  obtain ⟨δPair,hδP,hδP1,hAll⟩ := UniformOutgoingPairImpulseRateC1.uniform_budget hrn hap hapmax hrnmax
  obtain ⟨Kmin,hKmin,hCostAll⟩ := Scales.OutgoingPairConcentrationCostSmall.exists_threshold hq hap hc hδP Kgeo
  refine ⟨Kmin,hKgeo.trans ((le_max_right 1 Kgeo).trans hKmin),δPair,hδP,hδP1,?_⟩
  intro Cinit hCinit
  obtain ⟨Rpair,hR,hRr,hRl,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,hFactory⟩ := hAll Cinit hCinit
  refine ⟨Rpair,hR,hRr,hRl,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,?_⟩
  intro K hK
  have hKg : Kgeo ≤ K := (le_max_right 1 Kgeo).trans (hKmin.trans hK)
  have hK16 : 16 ≤ K := by linarith only [hKgeo,hKg]
  obtain ⟨Cgrow,hCg,hUse⟩ := hFactory K c hK16 hc hcmax
  obtain ⟨targetG,hTargetG,hGeomAll⟩ := hGeometry K hKg Cgrow hCg
  let target := min targetG (Scales.OutgoingPairGrowthGuardSmall.allowance Cgrow)
  have hCg0 : 0 < Cgrow := zero_lt_one.trans_le hCg
  have hTarget : 0 < target := lt_min hTargetG (by
    unfold Scales.OutgoingPairGrowthGuardSmall.allowance; positivity)
  refine ⟨Cgrow,hCg,target,hTarget,?_⟩
  intro Lbase
  obtain ⟨Lc,hLc,hLc0,hCost⟩ := hCostAll Lbase
  obtain ⟨Lg,hLg,hGeom⟩ := hGeomAll Lc
  obtain ⟨hAllowance,hAllowance1,Lw,hLw,hLw0,hGrowth⟩ :=
    Scales.OutgoingPairGrowthGuardSmall.exists_threshold hq hCg Lg
  obtain ⟨L₀,hL₀,hL₀0,hEta⟩ := Scales.SourceEtaSmall.exists_threshold hq hηP Lw
  refine ⟨L₀,hLc.trans (hLg.trans (hLw.trans hL₀)),?_⟩
  intro L hLate
  have hLwL : Lw ≤ L := hL₀.trans hLate
  have hLgL : Lg ≤ L := hLw.trans hLwL
  have hLcL : Lc ≤ L := hLg.trans hLgL
  intro T δ s ellCenter ell02 ell13 S n N hT hT1 hL hScale hδ hδmax hSmall hmargin hnN hrmax
    Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
    hcarrier hPoint hPatch02 hPatch13 hSameRemote hlocal hsep tin htin hS hEnd
    hell02 hell13 hPair02 hPair13 hMargin b₀ hDisk hEntry hEntry24 hEntrySupport
    a ha u hSource qrot E hEtaE hETarget
  dsimp only
  intro hEv0 hEm0
  have hEallow : E ≤ Scales.OutgoingPairGrowthGuardSmall.allowance Cgrow :=
    hETarget.trans (min_le_right _ _)
  have hEmax : E ≤ 1 := hEallow.trans hAllowance1
  have hClock := (HierarchyRemoteClockCapsC1.stage_duration htin hS.le hEnd hT1).2.1
  have hGrowthSmall : Cgrow*(E+HierarchyRemoteClockCapsC1.clockCap q L n*S) ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hClock) hCg0.le).trans
      ((hGrowth L hLwL).2.2 E hEallow)
  have hSource0 := hSource
  obtain ⟨_,hu,hA,hV,hU,hC,hR0,hDir⟩ := hSource
  have hStage := hUse hT hT1 hq hL hScale hδ hδmax hSmall hmargin hnN hrmax
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
    hcarrier hPoint hPatch02 hPatch13 hSameRemote hlocal hsep tin htin hS hEnd hell02 hell13
    hPair02 hPair13 hMargin b₀ hDisk hEntry hEntry24 hEntrySupport
    (hEta L hLate n).2.1 ((hCost K hK L hLcL).le) ha u hu hA hV hU hC hR0 hDir qrot E
    hEtaE hEmax hGrowthSmall hEv0 hEm0
  change MatchedTriggeredOutgoingImpulse.OutgoingStageData q L T tin S rn ap Rpair Cpair Cgrow K E N n Ω μ u qrot at hStage
  refine ⟨hStage,?_,?_⟩
  · obtain ⟨P02,B02,P13,B13,h02,h13,hAllFour,_⟩ := hStage
    intro σ hσ i
    have hτ : 0 < Scales.tau q L n := Scales.tau_pos q L n
    have ht : tin+Scales.tau q L n*σ ∈ Icc (0:ℝ) T :=
      ⟨add_nonneg htin (mul_nonneg hτ.le hσ.1),
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hσ.2 hτ.le)).trans hEnd⟩
    have hp := ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at _ ht)
      (htr n hnN i _ ht) (memLp_one_iff_integrable.mp (h1 n hnN i)) (hpos n hnN i)
    exact pair_quantity (Scales.d_pos q L n) hτ (Scales.eta_pos q L n) htin (μ n)
      (velocity tin (Scales.tau q L n) (Scales.d q L n) (fun t => canonicalVelocity (Ω t)))
      h02 h13 hAllFour σ hσ i
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN i) (h1 n hnN i) _ ht).1
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN i) (hTop n hnN i) _ ht).1
      hp.2.1 (hp.2.2.trans (hmass n hnN i))
  · exact hGeom L hLgL qrot ha hSource0 htin hS.le hEnd hT1
      (hETarget.trans (min_le_left _ _)) hStage


end EulerLean.Patch.BootstrapNormalizedPairFactory
