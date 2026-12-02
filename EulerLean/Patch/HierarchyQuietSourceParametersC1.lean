import EulerLean.Patch.HierarchyQuietSelectionC1
import EulerLean.Scales.SourceComparisonShortClock

/-!
# ONE quiet hierarchy scale with all source-comparison thresholds

Source PDF23,26--27,48,68--69. The quiet concentration constant, Cvar and
BRef are fixed FIRST. For EVERY later positive technical eta/time tolerance
and nonnegative schedule coefficient, ONE L precedes every cutoff, history
and query. The
actual quiet Euler-family/selected-datum output and EVERY original quiet
margin are retained literally. Genuine uniform eta and larger-index clock
thresholds are intersected before calling the actual quiet selector ONCE.

For every k<n, an honest finite schedule bounds ORIGINAL physical age
T/tau_k by the prior technical time tolerance. These numerical tolerances
can be the constants already produced by actual source Lemma3.4; no
History/comparison theorem is assumed or replaced here. This theorem does
not establish the schedule, stopped triggered geometry, relative forcing,
positive crossing or nested shooting. No phase/age reset or per-N L occurs.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSourceParametersC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic Vortex
open QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

theorem exists_constants {q Cfr : ℝ} (hq : 3≤q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (ε δ r : ℝ)
    (hε : 0<ε) (hδ : 0<δ) (hδmax : δ≤1/64)
    (hr : 0<r) (hrmax : r≤1/32) (degrees : Finset ℕ) :
    ∃ η₀>0,η₀<1 ∧ ∃ C≥1,
    let Cvar:=2*C
    let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∀ηcmp Tcmp Csched:ℝ,0<ηcmp→0<Tcmp→0≤Csched→
    ∀ L₀ : ℝ, ∃ L:ℝ,L₀≤L ∧ Real.log 8≤L ∧ Real.log 2≤3*Scales.alpha q*L ∧
      (∀ n:ℕ,0<Scales.eta q L n ∧ Scales.eta q L n<η₀ ∧ Scales.eta q L n<1) ∧
      (∀ n:ℕ,Scales.eta q L n<r/2) ∧
      (∀ n:ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n) ∧ Scales.ScaleMarginsAt q L ∧
      (∀ m∈degrees,Scales.varianceMarginSup q L m<ε) ∧ Scales.distanceMarginSup q L<ε ∧
      (∑' n:ℕ,Scales.tau q L n*(1+Scales.ell q L n))<ε ∧
      (∀ n:ℕ,BRef*Scales.ReferenceBox.width q L n<1/16) ∧
      (∀ n:ℕ,Scales.a q L n+2*Scales.d q L n≤δ*Scales.R L n/2) ∧
      (∀ n:ℕ,
        ((136+8*HierarchySourceMidpointScaleC1.offsetConstant Cvar)*
          Scales.h L^Scales.beta q*Scales.R L n+
          33792*Cvar*(Scales.d q L n/Scales.tau q L n)*(Scales.eta q L n)^2≤
            δ*Scales.R L n/4) ∧
        ((2+r)*Scales.d q L n≤δ*Scales.R L n/2)) ∧
      (∀n:ℕ,Scales.eta q L n<ηcmp) ∧
      (∀k n N:ℕ,k<n→∀T:ℝ,0≤T→
        T≤Csched*(∑j∈Finset.Icc n N,Scales.tau q L j*(1+Scales.ell q L j))→
        T/Scales.tau q L k<Tcmp) ∧
      ∀ N:ℕ,∃ e:∀p:Parameters q L BRef N,
        LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (initial q L BRef p),
      (∀p,Theorem12EvolutionConclusions (e p)) ∧
      TagData e ∧ PartitionData e ∧ FactoryData e ∧ MomentData e ∧
      Continuous (fun z:Parameters q L BRef N × Icc (0:ℝ) 1=>normalizedCenters e z.1 z.2) ∧
      Continuous (fun z:Parameters q L BRef N × Icc (0:ℝ) 1=>unstable e z.1 z.2) ∧
      (∀p:Parameters q L BRef N,unstable e p 0=p.val) ∧
      QuietHierarchyInitialCarrier.PrefixData e δ ∧
      ∃pquiet:Parameters q L BRef N,
      (∀t∈Icc (0:ℝ) 1,∀n:Fin (N+1),
        |unstable e pquiet t n|≤BRef*Scales.ReferenceBox.width q L n) ∧
      ∀t∈Icc (0:ℝ) 1,∀n:Fin (N+1),
        let μ:=QuietHierarchyInitialCarrier.tag e pquiet n
        let μ0:=QuietHierarchyInitialCarrier.initialTag q L BRef pquiet n
        let F:=IntervalContinuousFlow.forward 1 (fun s=>canonicalVelocity ((e pquiet).vorticity s))
        let Z:=TransportedCanonicalReference.reference 1 (e pquiet).vorticity
        let axes:=CenteredChart.axesCLM (fun j=>center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ j t)))
        axes∈interior SourceQuietChartClosure.sourceBox ∧
        SourceSupportRadiusContinuity.rawRadius μ0 F (centers μ) t<Scales.d q L n*(r/2) ∧
        SourceSupportRadiusContinuity.rawRadius μ0 F (fun _ s=>Z s+(Scales.R L n:Plane)) t<δ*Scales.R L n ∧
        (∑j:Fin 4,variance (μ j t))<8*C*(Scales.a q L n)^2 :=by
  dsimp only
  obtain ⟨η0,hη0,hη01,C,hC,hAll⟩:=HierarchyQuietSelectionC1.exists_constants
    hq hCfr ε δ r hε hδ hδmax hr hrmax degrees
  refine ⟨η0,hη0,hη01,C,hC,?_⟩
  intro ηcmp Tcmp Csched hηcmp hTcmp hCsch L0
  obtain ⟨Lη,hLη,_hLη0,hEtaLate⟩:=Scales.SourceEtaSmall.exists_threshold hq hηcmp L0
  obtain ⟨Lt,hLate⟩:=eventually_atTop.mp
    (Scales.SourceComparisonShortClock.eventually_finite_schedule hq hCsch hTcmp)
  obtain ⟨L,hLower,hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,hFamilies⟩:=hAll (max Lη Lt)
  have hηL:Lη≤L:=(le_max_left _ _).trans hLower
  have htL:Lt≤L:=(le_max_right _ _).trans hLower
  exact ⟨L,hLη.trans hηL,hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,(fun n=>(hEtaLate L hηL n).2.1),(hLate L htL).2.2,hFamilies⟩

end EulerLean.Patch.HierarchyQuietSourceParametersC1
