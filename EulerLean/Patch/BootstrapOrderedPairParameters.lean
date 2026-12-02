import EulerLean.Patch.BootstrapReferenceUniformGap
import EulerLean.Patch.BootstrapStaticCompatibility
import EulerLean.Patch.SourceSeparatedBootstrap
import EulerLean.Patch.Proposition43

/-! Genuine ordering of the fixed reference and separated-pair suppliers.
The absolute reference gap fixes the pair clearance before K. The single
technical witness and inherited arc allowance then precede Cpair. All
actual raw pair hypotheses remain literal; none is inferred from a cost
certificate or from an unavailable future stage. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOrderedPairParameters
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapChartConcentration BootstrapChartAllowanceUniform BootstrapStaticCompatibility
open scoped ENNReal Topology

/-- The literal original-data pair application, specialized only to the
absolute ap=1/2, rn=1/128, clearance=1/16; OUTPUT, never a premise of the chooser. -/
def PairAt (q L ε₀ K Cinit Rpair Cpair Cgrow target : ℝ) : Prop :=
  let rn : ℝ := 1/128
  let ap : ℝ := 1/2
  let c : ℝ := 1/16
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
    {a C0:ℝ} (_ha:a<0) (u:ℝ→VortexState)
    (_hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C0 u)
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
      |inner ℝ (GeneralPairs.q (b t)) (perp e)|≤ε₀/2* inner ℝ (GeneralPairs.q (b t)) e

/-- One physical quantity consumer of exactly the retained signed active
packet. Zero duration uses the same closed physical output separately. -/
theorem weighted_quantity {q L H te S cap : ℝ} {N n : ℕ} {hq : 1<q} {h : Pair q L N hq}
    {C : Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}
    (hg : Regime C B r h H) (hO : Outputs C B h H cap) (hn : n<N)
    (hit : outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te) (hS : 0≤S)
    (hEnd : te+tau q L n*S≤H)
    (hChart : inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (te+tau q L n*S))
    (t : ℝ) (ht : t∈Icc (0:ℝ) (te+tau q L n*S)) (i : Fin 4) :
    BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n) (tags h 1 n i t)≤C.Crot := by
  obtain ⟨Φ,G,hstep⟩:=hO.2 n hn
  have hdata := (hstep hit hS hEnd hChart).2.2
  by_cases hp : 0<te+tau q L n*S
  · exact Proposition43.weighted_quantity hg hn hdata hp hEnd ht i
  · exact ((hO.1 ⟨ht.1.trans ht.2,hEnd⟩ hn.le 1 hChart).1 t ht).1 i

/-- The pair small-cost threshold is chosen at a fixed absolute clearance
before K. ONE reference/technical/arc tuple is then retained while the
actual inherited allowance selects Cpair; a common cofinal L pays both. -/
theorem exists_parameters {q δloc hStar δstar ε₀ Cfr : ℝ} (h3 : 3≤q)
    (hlo : 0<δloc) (hloMax : δloc<1/64) (hh : 0<hStar) (hU : 2*hStar≤1/16)
    (hδ : 0<δstar) (hδMax : δstar≤1/16) (hε : 0<ε₀) (hεMax : ε₀≤1/16)
    (B : BootstrapRegimeComparison.Constants) (hB : B.admissible)
    (hfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr) (degrees : Finset ℕ) :
    ∃ K ≥ max 1024 (4096/ε₀), ∃ (δPair : ℝ), 0<δPair ∧ δPair≤1 ∧
    ∃ (r : Reference) (δarc Tplus : ℝ), 0<δarc ∧ δarc≤1/128 ∧ r.Ta<Tplus ∧
    let base := BootstrapReferenceParameters.constants δloc hStar δstar (1/8) δarc K Tplus ε₀
      1 1 1 1 1 1 1 1
    let Ccap := HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar B.sEnt B.Cw B.cw lambda
    ∃ Ctech ≥ 1, ∃ Carc ≥ 1,
    let Cinit := BootstrapArcMaterial.entryAllowance (2*Carc)
    ∃ Rpair > 0, Rpair < 3*(1/128:ℝ)/4 ∧ Rpair ≤ ((1/2:ℝ)/2)/32 ∧
    ∃ ηPair > 0, ηPair<1 ∧ ηPair<Rpair ∧ ∃ Cpair ≥ 1, ∃ Cgrow ≥ 1, ∃ target > 0,
    let χ := max (analyticConstants base Ctech Ccap).Cχ (512*(2*base.C₀*base.Kout+12+2*base.C₀))
    let C := laterConstants base Ctech Ccap Carc Cpair χ
    r.valid C ∧ 4≤C.c₀*C.Kout ∧ 512*(2*C.C₀*C.Kout+12+2*C.C₀)≤C.Cχ ∧
    ∃ w > 0, w<r.Ta ∧ r.Ta+w<C.Tplus ∧ ∀ accuracy > 0, ∀ Lbase : ℝ,
    ∃ L ≥ Lbase, Real.log 8≤L ∧ PairAt q L ε₀ K Cinit Rpair Cpair Cgrow target ∧
    BootstrapInitialRegime.Realized q L C B r ∧
    ∀ {N : ℕ} {hq₀ : 1<q} {h : Pair q L N hq₀} {H ψ : ℝ},
      Regime C B r h H → Prepared h C.BRef (r.orbit r.Ta) ψ →
      Outputs C B h H Ccap ∧ Proposition45Parameters.conclusion (H:=H) C h ∧
      ArcOutput C r h H ∧ ∀ n : ℕ, n<N → ∀ ts : ℝ,
      positive q L N n H C.hStar C.Rout (tags h)=some ts →
      ∀ turn : ℕ→Circle, Matched C r h H turn → CrossingOutput C r h H ts w accuracy n turn := by
  obtain ⟨Kmin,hKmin,δPair,hδP,hδP1,hPair⟩ :=
    SourceSeparatedBootstrap.exists_pair_constants h3 hε (hεMax.trans (by norm_num))
      (show (0:ℝ)<1/128 by norm_num) (show (0:ℝ)<1/2 by norm_num) le_rfl
      (by norm_num) (show (0:ℝ)<1/16 by norm_num) (by norm_num)
  let K := max Kmin (max 1024 (4096/ε₀))
  have hK : max 1024 (4096/ε₀)≤K := le_max_right _ _
  obtain ⟨r,δarc,Tplus,hda,hdaMax,hTa,href⟩ :=
    BootstrapReferenceUniformGap.exists_reference hlo hloMax hh hU hδ hδMax hε hεMax K hK
  let base := BootstrapReferenceParameters.constants δloc hStar δstar (1/8) δarc K Tplus ε₀
    1 1 1 1 1 1 1 1
  let Ccap := HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar B.sEnt B.Cw B.cw lambda
  obtain ⟨hv,hCone⟩ := href 1 1 1 1 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
  obtain ⟨Ctech,hTech,Carc,hCarc,hStatic⟩ := BootstrapStaticCompatibility.of_reference h3 base hv B hB hfr
    hU hδMax (by norm_num [base,BootstrapReferenceParameters.constants]) hdaMax hCone degrees
  let Cinit := BootstrapArcMaterial.entryAllowance (2*Carc)
  have hCinit : 0≤Cinit := zero_le_one.trans (le_max_left _ _)
  obtain ⟨Rpair,hR,hRr,hRl,ηPair,hη,hη1,hηR,Cpair,hCp,hFactory⟩ := hPair Cinit hCinit
  obtain ⟨Cgrow,hCg,target,hTarget,hScale⟩ := hFactory K (le_max_left _ _)
  obtain ⟨hvalid,hcone,hχ,w,hw,hwTa,hwEnd,hShared⟩ := hStatic Cpair hCp
  refine ⟨K,hK,δPair,hδP,hδP1,r,δarc,Tplus,hda,hdaMax,hTa,
    Ctech,hTech,Carc,hCarc,Rpair,hR,hRr,hRl,ηPair,hη,hη1,hηR,Cpair,hCp,
    Cgrow,hCg,target,hTarget,hvalid,hcone,hχ,w,hw,hwTa,hwEnd,?_⟩
  intro accuracy hAccuracy Lbase
  obtain ⟨Lp,hLp,hUse⟩ := hScale Lbase
  obtain ⟨L,hL,hLog,hZero,hAll⟩ := hShared accuracy hAccuracy Lp
  exact ⟨L,hLp.trans hL,hLog,hUse L hL,hZero,hAll⟩

end EulerLean.Patch.BootstrapOrderedPairParameters
