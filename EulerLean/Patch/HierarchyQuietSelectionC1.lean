import EulerLean.Patch.HierarchyQuietPhysicalFacesC1
import EulerLean.Foundation.FiniteBoxNoRetraction

/-!
# Actual finite quiet Euler selection

Source PDF pp.68--69, the quiet-data part of Proposition6.7. The actual
technical witness at fixed numeric Ccap is retained before Cvar/BRef/L,
and the SAME selected-L generic quiet capability is retained before the
entire old family/selection output. ONE L precedes every finite cutoff. The genuine Euler parameter family is
constructed ONCE per cutoff with all factory, transport, moment, joint
continuity and literal initial-trace outputs retained. The proved physical
outward face jets and genuine finite-box no-retraction theorem select an
actual parameter whose literal global U stays in the original box for the
whole CLOSED unit interval. Actual non-U continuation then supplies chart
interior, strict core and macro bounds and summed variance on that SAME
evolution. No face, exit map, future guard or selected path is assumed.

The original physical clocks, full-history reference, original disk age
and original representatives remain unchanged. This proves only quiet
selection; the triggered hierarchy, relative forcing and nested phase
shooting are separate obligations, as is the exact main theorem.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectionC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic Vortex
open QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

theorem exists_constants_with_allowance_and_gap {q Cfr Ccap c : ℝ} (hq : 3≤q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hCap:HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda≤Ccap)
    (hc : 0<c) (hcmax : c≤1/4)
    (ε δ r : ℝ)
    (hε : 0<ε) (hδ : 0<δ) (hδmax : δ≤1/64)
    (hr : 0<r) (hrmax : r≤1/32) (degrees : Finset ℕ) :
    ∃ η₀>0,η₀<1 ∧ ∃ C≥1,
    HierarchyQuietConcentrationC1.TechnicalData r Ccap η₀ C ∧
    let Cvar:=2*C
    let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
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
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ r C ∧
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
  classical
  obtain ⟨η0,hη0,hη01,C,hC,hTechnical,hAll⟩:=
    HierarchyQuietPhysicalFacesC1.exists_constants_with_allowance_and_gap
      hq hCfr hCap hc hcmax ε δ r hε hδ hδmax hr hrmax degrees
  refine ⟨η0,hη0,hη01,C,hC,hTechnical,?_⟩
  intro L0
  obtain ⟨L,hLower,hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,hGeneric,hActual⟩:=hAll L0
  refine ⟨L,hLower,hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,hGeneric,?_⟩
  intro N
  let B:=HierarchyQuietUnstableFacesC1.referenceConstant (2*C)
  have hCvar:0≤2*C:=by linarith only [hC]
  have hShape:0<HierarchySourceStableBoundC1.shapeConstant:=
    (Classical.choose_spec HierarchySourceShapeDynamicsC1.exists_bound).1
  have hOffset:0≤HierarchySourceMidpointScaleC1.offsetConstant (2*C):=
    (sq_nonneg _).trans (le_max_right _ _)
  have hB:0<B:=by
    dsimp only [B,HierarchyQuietUnstableFacesC1.referenceConstant,
      HierarchySourceStableBoundC1.stableConstant]
    positivity
  have hWidths (n:Fin (N+1)):0<B*Scales.ReferenceBox.width q L n:=by
    have hτ:=Scales.tau_pos q L n
    have hh:=Scales.h_pos L
    dsimp only [Scales.ReferenceBox.width]
    positivity
  obtain ⟨e,hE,hTag,hPart,hFactory,hMoment,hCenters,hU,hTrace,hPrefix⟩:=
    QuietHierarchyInitialCarrier.exists_family hq (Scales.L_pos_of_log_eight_le hL8).le
      hδ hBox hStatic N
  obtain ⟨hNonU,hFace,hInitialFace⟩:=hActual hTag hPrefix
  obtain ⟨pquiet,hQuiet⟩:=FiniteBoxNoRetraction.exists_stays hWidths zero_lt_one
    (fun p t=>unstable e p t) hU hTrace hFace hInitialFace
  exact ⟨e,hE,hTag,hPart,hFactory,hMoment,hCenters,hU,hTrace,hPrefix,pquiet,hQuiet,
    hNonU pquiet 1 zero_le_one le_rfl hQuiet⟩


theorem exists_constants {q Cfr : ℝ} (hq : 3≤q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (ε δ r : ℝ)
    (hε : 0<ε) (hδ : 0<δ) (hδmax : δ≤1/64)
    (hr : 0<r) (hrmax : r≤1/32) (degrees : Finset ℕ) :
    ∃ η₀>0,η₀<1 ∧ ∃ C≥1,
    let Cvar:=2*C
    let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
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
  obtain ⟨η0,hη0,hη01,C,hC,_hTechnical,hAll⟩:=exists_constants_with_allowance_and_gap
    hq hCfr (le_refl _) (by norm_num : (0:ℝ)<1/4) (le_refl (1/4:ℝ))
    ε δ r hε hδ hδmax hr hrmax degrees
  refine ⟨η0,hη0,hη01,C,hC,?_⟩
  intro L0
  obtain ⟨L,hLower,hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,_hGeneric,hActual⟩:=hAll L0
  exact ⟨L,hLower,hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,hActual⟩

end EulerLean.Patch.HierarchyQuietSelectionC1
