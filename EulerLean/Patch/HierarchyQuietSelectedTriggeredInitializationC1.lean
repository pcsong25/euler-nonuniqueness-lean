import EulerLean.Patch.HierarchyQuietSelectionC1
import EulerLean.Patch.OriginalTopInitializationAbove
import EulerLean.Patch.OriginalDonorScaleChoice

/-!
# The selected quiet datum and one original triggered family

Printed68--69. Keep the quiet selector's OWN parameter box. ONE uniform
outgoing initialization then precedes the final cofinal quiet scale choice.
The SAME selected pquiet gives one triggered family before every angle;
only top-index initial disks are replaced. All lower traces are literal.
The separate lower constants in mixed375 are not identified or applied.
The section K is large enough for both actual outgoing continuations.
The fixed numeric allowance retains ONE global technical witness before
Cvar/Bquiet and the SAME selected-L generic quiet capability before every
cutoff. The top initialization now also records the common donor section
bound. The original family and the physical-zero matching are retained.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedTriggeredInitializationC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

/-- The complete chosen-scale quiet numerical output. -/
def QuietNumericalData (q L B ε δ r η₀ Cvar:ℝ) (degrees:Finset ℕ):Prop:=
Real.log 8≤L ∧ Real.log 2≤3*Scales.alpha q*L ∧
      (∀ n:ℕ,0<Scales.eta q L n ∧ Scales.eta q L n<η₀ ∧ Scales.eta q L n<1) ∧
      (∀ n:ℕ,Scales.eta q L n<r/2) ∧
      (∀ n:ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n) ∧ Scales.ScaleMarginsAt q L ∧
      (∀ m∈degrees,Scales.varianceMarginSup q L m<ε) ∧ Scales.distanceMarginSup q L<ε ∧
      (∑' n:ℕ,Scales.tau q L n*(1+Scales.ell q L n))<ε ∧
      (∀ n:ℕ,B*Scales.ReferenceBox.width q L n<1/16) ∧
      (∀ n:ℕ,Scales.a q L n+2*Scales.d q L n≤δ*Scales.R L n/2) ∧
      (∀ n:ℕ,
        ((136+8*HierarchySourceMidpointScaleC1.offsetConstant Cvar)*
          Scales.h L^Scales.beta q*Scales.R L n+
          33792*Cvar*(Scales.d q L n/Scales.tau q L n)*(Scales.eta q L n)^2≤
            δ*Scales.R L n/4) ∧
        ((2+r)*Scales.d q L n≤δ*Scales.R L n/2))

/-- The complete quiet family and selected-reference output, only as OUTPUT. -/
def QuietData (q L B δ r C:ℝ) (N:ℕ) {hq0:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p))
    (pquiet:Parameters q L B N):Prop:=
(∀p,Theorem12EvolutionConclusions (eQ p)) ∧
      TagData eQ ∧ PartitionData eQ ∧ FactoryData eQ ∧ MomentData eQ ∧
      Continuous (fun z:Parameters q L B N × Icc (0:ℝ) 1=>normalizedCenters eQ z.1 z.2) ∧
      Continuous (fun z:Parameters q L B N × Icc (0:ℝ) 1=>unstable eQ z.1 z.2) ∧
      (∀p:Parameters q L B N,unstable eQ p 0=p.val) ∧
      QuietHierarchyInitialCarrier.PrefixData eQ δ ∧
      (∀t∈Icc (0:ℝ) 1,∀n:Fin (N+1),
        |unstable eQ pquiet t n|≤B*Scales.ReferenceBox.width q L n) ∧
      ∀t∈Icc (0:ℝ) 1,∀n:Fin (N+1),
        let μ:=QuietHierarchyInitialCarrier.tag eQ pquiet n
        let μ0:=QuietHierarchyInitialCarrier.initialTag q L B pquiet n
        let F:=IntervalContinuousFlow.forward 1 (fun s=>canonicalVelocity ((eQ pquiet).vorticity s))
        let Z:=TransportedCanonicalReference.reference 1 (eQ pquiet).vorticity
        let axes:=CenteredChart.axesCLM (fun j=>CorrectedEnergyStatic.center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ j t)))
        axes∈interior SourceQuietChartClosure.sourceBox ∧
        SourceSupportRadiusContinuity.rawRadius μ0 F (ClusterCorrectedTransport.centers μ) t<Scales.d q L n*(r/2) ∧
        SourceSupportRadiusContinuity.rawRadius μ0 F (fun _ s=>Z s+(Scales.R L n:Plane)) t<δ*Scales.R L n ∧
        (∑j:Fin 4,CorrectedEnergyStatic.variance (μ j t))<8*C*(Scales.a q L n)^2

/-- Uniform numerical and original angular initialization, with the fixed
section scale large enough for the finest and ordinary donor estimates. -/
def TopUniformData (q B rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ:ℝ) (u:ℝ→VortexState) (hq:3≤q):Prop:=
∀ L : ℝ, Ltop ≤ L →
          ((Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*Scales.alpha q*L ∧
          (∀ n : ℕ, B*Scales.ReferenceBox.width q L n < 1/16) ∧
          (∀ n : ℕ, 0 < Scales.eta q L n ∧ Scales.eta q L n < ηPair ∧
            Scales.eta q L n < rn ∧ Scales.eta q L n < 1) ∧
          (∀ n : ℕ, Scales.a q L n + max 2 ‖centralState (u 0).1 (u 0).2‖*Scales.d q L n ≤ δ*Scales.R L n/2) ∧
          136*Scales.h L^Scales.beta q < δ ∧
          Scales.OutgoingPairConcentrationCostSmall.cost q L ap (ap/2) K < δPair ∧
          ∀ n : ℕ, Cstar*((Scales.eta q L n)^2+320*Scales.h L^Scales.beta q) ≤ 1/8) ∧
          ∀ h : OriginalDonorScaleChoice.Admissible q rn ap δ, OriginalDonorScaleChoice.minimum B h ≤ K) ∧
          ∀ (N : ℕ) (p : Parameters q L B N),
            ∃ e : ∀ ψ : ℝ, LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
                (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ),
              TriggeredHierarchyTopInitializationUniformC1.TopInitializationData q L B rn ap Rpair Cpair Cstar K N p u
                (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) e

/-- Actual physical-zero equality at EVERY strictly lower original label. -/
def LowerMatchingData (q L B:ℝ) (N:ℕ) (pquiet:Parameters q L B N) (u:ℝ→VortexState)
    {hq0:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B pquiet (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀i:Fin 4,
    let b:=QuietHierarchyEulerParameterFamily.centers q L B pquiet (n,i)
    let μQ:=QuietHierarchyInitialCarrier.tag eQ pquiet n i 0
    let μT:=TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ n i 0
    TriggeredHierarchyInitialData.centers q L B pquiet (u 0) ψ (n,i)=b ∧
    TriggeredHierarchyFiniteTagDataC1.initialTag q L B pquiet (u 0) ψ n i=
      QuietHierarchyInitialCarrier.initialTag q L B pquiet n i ∧ μT=μQ ∧
    Integrable (fun x:Plane=>μT x •x) volume ∧ Integrable (fun x:Plane=>μQ x •x) volume ∧
    CorrectedEnergyStatic.center μT=b ∧ CorrectedEnergyStatic.center μQ=b

theorem exists_constants_with_allowance_and_gap {q Cfr Ccap c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hCap:HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda≤Ccap)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Ccap ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ rn Cquiet ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT:=by
  have hrn32:rn≤1/32:=by linarith only [hrnmax,hapmax]
  obtain ⟨ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,hQuiet⟩:=HierarchyQuietSelectionC1.exists_constants_with_allowance_and_gap
    hq hCfr hCap hc hcmax ε δ rn hε hδ hδmax hrn hrn32 degrees
  let B := HierarchyQuietUnstableFacesC1.referenceConstant (2*Cquiet)
  have hRanges : OriginalDonorScaleChoice.Admissible q rn ap δ :=
    ⟨hq,hrn,hap,hapmax,hrnmax,hδ,hδmax⟩
  obtain ⟨Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,hScaleK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform⟩:=
    OriginalTopInitializationAbove.exists_above hq hrn hap hapmax hrnmax hδ hδmax
      B Lbase (OriginalDonorScaleChoice.minimum B hRanges)
  have hPrepared : TopUniformData q B rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq :=
    fun L hL => ⟨⟨(hUniform L hL).1,fun _ => hScaleK⟩,(hUniform L hL).2⟩
  refine ⟨ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,
    ηPair,hηP,hηP1,hηPR,Cpair,hCpair,K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,
    hLtop0,hPrepared,?_⟩
  intro Lrequest
  obtain ⟨L,hLLrequest,hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,hTime,
    hBox,hStatic,hMacroAll,hGeneric,hQuietAt⟩:=hQuiet (max Ltop Lrequest)
  have hLLtop:Ltop≤L:=(le_max_left _ _).trans hLLrequest
  refine ⟨L,hLLrequest,?_,hGeneric,?_⟩
  · exact ⟨hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,hTime,hBox,hStatic,hMacroAll⟩
  intro N
  obtain ⟨eQ,hQE,hQTag,hQPart,hQFactory,hQMoment,hQCenters,hQU,hQTrace,hQPrefix,pquiet,hQSafe,hQStrict⟩:=
    hQuietAt N
  obtain ⟨eT,hTData⟩:=(hUniform L hLLtop).2 N pquiet
  refine ⟨eQ,pquiet,⟨hQE,hQTag,hQPart,hQFactory,hQMoment,hQCenters,hQU,hQTrace,hQPrefix,hQSafe,hQStrict⟩,
    eT,hTData,?_⟩
  intro ψ n hn i
  have hInitial:=TriggeredHierarchyInitialData.lower_initial_eq pquiet (u 0) ψ n hn i
  have hQ0:=((hQTag pquiet).2.2.2.2 (n,i)).2.1
  have hT0:=hTData.2.2.2.2.2.2.1 ψ n hn i
  have hCurrent:TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ n i 0=
      QuietHierarchyInitialCarrier.tag eQ pquiet n i 0:=by
    simpa only [TriggeredHierarchyFiniteTagDataC1.tag,QuietHierarchyInitialCarrier.tag,
      dif_pos hn.le,Fin.eta,QuietHierarchyEulerParameterFamily.radii] using hT0.trans hQ0.symm
  have hRows:=TriggeredHierarchyInitialData.disk_moments pquiet (u 0) ψ (n,i)
  rw [hInitial.2] at hRows
  have hTIntegral:Integrable (fun x:Plane=>TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ n i 0 x •x) volume:=by
    simpa only [TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hn.le,Fin.eta,hT0] using hRows.1
  have hQIntegral:Integrable (fun x:Plane=>QuietHierarchyInitialCarrier.tag eQ pquiet n i 0 x •x) volume:=by
    rw [←hCurrent]
    exact hTIntegral
  refine ⟨hInitial.1,?_,hCurrent,hTIntegral,hQIntegral,?_,?_⟩
  · simpa only [TriggeredHierarchyFiniteTagDataC1.initialTag,QuietHierarchyInitialCarrier.initialTag,
      dif_pos hn.le,Fin.eta,QuietHierarchyEulerParameterFamily.radii] using hInitial.2
  · change (∫x:Plane,TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ n i 0 x •x)=_
    simpa only [TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hn.le,Fin.eta,hT0,hInitial.1] using hRows.2
  · rw [←hCurrent]
    change (∫x:Plane,TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ n i 0 x •x)=_
    simpa only [TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hn.le,Fin.eta,hT0,hInitial.1] using hRows.2


theorem exists_constants {q Cfr rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    let Cvar:=2*Cquiet
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT:=by
  obtain ⟨ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,_hTechnical,Rpair,hRp,hRrn,hRap,
    δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,K,hK,a,ha,u,C₀,hC₀,hSelected,
    Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,hQuiet⟩:=exists_constants_with_allowance_and_gap
      hq hCfr (le_refl _) (by norm_num : (0:ℝ)<1/4) (le_refl (1/4:ℝ))
      ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,
    ηPair,hηP,hηP1,hηPR,Cpair,hCpair,K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,
    hLtop0,hUniform,?_⟩
  intro Lrequest
  obtain ⟨L,hLower,hNumerical,_hGeneric,hFamilies⟩:=hQuiet Lrequest
  exact ⟨L,hLower,hNumerical,hFamilies⟩

end EulerLean.Patch.HierarchyQuietSelectedTriggeredInitializationC1
