import EulerLean.Patch.HierarchyQuietSelectedInitialAlignmentC1
import EulerLean.Patch.QuietHierarchyInitialDataC1

/-! Physical-zero alignment of the actual selected QUIET and TRIGGERED histories.
Source printed12,48,56,69. ONE selected family retains one L before all N.
Original moment rows precede normalization; lower matching stays at time zero. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedInitialComparisonC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 QuietHierarchyEulerParameterFamily CorrectedEnergyStatic
open ReceiverShootingPhaseInterval (mStar psiMinus psiPlus cw CW)
open ReceiverCoefficient SignedCoefficient
open scoped ENNReal Topology

/-- OUTPUT only: original quiet history0 and triggered history1 at physical zero. -/
def InitialComparisonData (q L B:ℝ) (N:ℕ) (p:Parameters q L B N) (u:ℝ→VortexState)
    {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,
    let μ:=fun (h:Fin 2) m i=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p m i 0
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ m i 0
    let b:=fun h m i=>center (μ h m i)
    (∀h m,m≤N→∀i,Integrable (fun x:Plane=>μ h m i x • x) volume ∧
      Integrable (fun y:Plane=>CanonicalSpatialRescaling.density (Scales.d q L m) 1 (μ h m i) y • y) volume ∧
      center (CanonicalSpatialRescaling.density (Scales.d q L m) 1 (μ h m i))=
        (Scales.d q L m)⁻¹ • b h m i) ∧
    (∀h m,m≤N→HierarchyAlignedPositions.center b h m=(Scales.R L m:Plane)) ∧
    (∀n≤N,∀k≤N,HierarchyAlignedPositions.alignedCenterDifference L b n k=0) ∧
    ∀k:Fin (N+1),(k:ℕ)<N→
      (∀i,μ 1 k i=μ 0 k i) ∧
      (∀h i,HierarchyAlignedPositions.normalizedPosition q L b h k i=
        CenteredGeometry.configuration 1 (p.val k) 0 0 0 i) ∧
      (HierarchyAlignedPositions.normalizedPosition q L b 0 k-
        HierarchyAlignedPositions.normalizedPosition q L b 1 k=0) ∧
      ∀h,
        let axes:=CenteredChart.axesCLM (fun i=>center
          (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ h k i)))
        axes.1=Reconstruction.fromSaddle 1 (p.val k) 0 0 ∧
        Complex.arg axes.1.1-SourceCommonPhasePaths.relativePhase axes.1/2=0

private theorem initial_comparison_data {q L B:ℝ} {N:ℕ} {hq₁:1<q}
    (p:Parameters q L B N) (u:ℝ→VortexState)
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hQ:TagData eQ) (hLower:LowerMatchingData q L B N p u eQ eT)
    (hInitial:InitialMeanData q L B N p u eT)
    (hAlignment:InitialAlignmentData q L B N p u eT):
    InitialComparisonData q L B N p u eQ eT:=by
  classical
  intro ψ
  dsimp only
  let μ:=fun (h:Fin 2) m i=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p m i 0
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ m i 0
  let b:=fun h m i=>center (μ h m i)
  have hQFirst (m:ℕ) (hm:m≤N) (i:Fin 4):
      Integrable (fun x:Plane=>QuietHierarchyInitialCarrier.tag eQ p m i 0 x • x) volume:=by
    simpa only [QuietHierarchyInitialCarrier.tag,dif_pos hm,QuietHierarchyEulerParameterFamily.radii] using
      ((QuietHierarchyInitialDataC1.moments hQ p ⟨m,Nat.lt_succ_of_le hm⟩).1 i).1
  have hQCenter (m:ℕ) (hm:m≤N) (i:Fin 4):
      center (QuietHierarchyInitialCarrier.tag eQ p m i 0)=
        (Scales.R L m:Plane)+Scales.d q L m •
          CenteredGeometry.configuration 1 (p.val ⟨m,Nat.lt_succ_of_le hm⟩) 0 0 0 i:=by
    simpa only [QuietHierarchyInitialCarrier.tag,dif_pos hm,QuietHierarchyEulerParameterFamily.radii,
      QuietHierarchyEulerParameterFamily.centers] using
      ((QuietHierarchyInitialDataC1.moments hQ p ⟨m,Nat.lt_succ_of_le hm⟩).1 i).2.2.1
  have hRows (h:Fin 2) (m:ℕ) (hm:m≤N) (i:Fin 4):
      Integrable (fun x:Plane=>μ h m i x • x) volume ∧
      Integrable (fun y:Plane=>CanonicalSpatialRescaling.density (Scales.d q L m) 1 (μ h m i) y • y) volume ∧
      center (CanonicalSpatialRescaling.density (Scales.d q L m) 1 (μ h m i))=
        (Scales.d q L m)⁻¹ • b h m i:=by
    have hi:Integrable (fun x:Plane=>μ h m i x • x) volume:=by
      fin_cases h
      · exact hQFirst m hm i
      · exact ((hInitial ψ ⟨m,Nat.lt_succ_of_le hm⟩).2.2.1 i).1
    exact ⟨hi,(SpatialDensityMoments.first_moment (Scales.d_pos q L m) hi).1,
      (SpatialDensityMoments.first_moment (Scales.d_pos q L m) hi).2⟩
  have hMean (h:Fin 2) (m:ℕ) (hm:m≤N):
      HierarchyAlignedPositions.center b h m=(Scales.R L m:Plane):=by
    fin_cases h
    · change SourceRigidResidual.mean (fun i=>center (QuietHierarchyInitialCarrier.tag eQ p m i 0))=_
      simp_rw [hQCenter m hm]
      let y:=CenteredGeometry.configuration 1 (p.val ⟨m,Nat.lt_succ_of_le hm⟩) 0 0 0
      have hSum:y 0+y 1+y 2+y 3=0:=CenteredGeometry.points_centered _ _ _
      change ((Scales.R L m:Plane)+Scales.d q L m • y 0+
        ((Scales.R L m:Plane)+Scales.d q L m • y 1)+
        ((Scales.R L m:Plane)+Scales.d q L m • y 2)+
        ((Scales.R L m:Plane)+Scales.d q L m • y 3))/4=_
      have hlin:((Scales.R L m:Plane)+Scales.d q L m • y 0+
          ((Scales.R L m:Plane)+Scales.d q L m • y 1)+
          ((Scales.R L m:Plane)+Scales.d q L m • y 2)+
          ((Scales.R L m:Plane)+Scales.d q L m • y 3))=
          4*(Scales.R L m:Plane)+Scales.d q L m • (y 0+y 1+y 2+y 3):=by
        simp only [Complex.real_smul]
        ring
      rw [hlin,hSum,smul_zero,add_zero]
      exact mul_div_cancel_left₀ _ (by norm_num)
    · exact (hInitial ψ ⟨m,Nat.lt_succ_of_le hm⟩).2.2.2.1
  refine ⟨hRows,hMean,?_,?_⟩
  · intro n hn k hk
    change HierarchyAlignedPositions.alignedCenterDifference L b n k=0
    simp only [HierarchyAlignedPositions.alignedCenterDifference,
      HierarchyAlignedPositions.centerDifference,hMean 0 k hk,hMean 1 k hk,
      hMean 0 n hn,hMean 1 n hn,sub_self,smul_zero]
  · intro k hk
    have hEqual (i:Fin 4):μ 1 k i=μ 0 k i:=(hLower ψ k hk i).2.2.1
    have hCenter (h:Fin 2) (i:Fin 4):b h k i=(Scales.R L k:Plane)+Scales.d q L k •
        CenteredGeometry.configuration 1 (p.val k) 0 0 0 i:=by
      fin_cases h
      · exact hQCenter k hk.le i
      · change center (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ k i 0)=_
        simpa only [if_neg hk.ne] using ((hInitial ψ k).2.2.1 i).2.2.1
    have hY (h:Fin 2) (i:Fin 4):HierarchyAlignedPositions.normalizedPosition q L b h k i=
        CenteredGeometry.configuration 1 (p.val k) 0 0 0 i:=by
      rw [HierarchyAlignedPositions.normalizedPosition,hMean h k hk.le,hCenter,
        add_sub_cancel_left,smul_smul,inv_mul_cancel₀ (Scales.d_pos q L k).ne',one_smul]
    refine ⟨hEqual,hY,?_,?_⟩
    · funext i
      change HierarchyAlignedPositions.normalizedPosition q L b 0 k i-
        HierarchyAlignedPositions.normalizedPosition q L b 1 k i=0
      rw [hY,hY,sub_self]
    · intro h
      have hT:=((hAlignment (fun _=>ψ)).2.2 k hk).2.2 0
      have hDensity (i:Fin 4):μ h k i=
          TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ k i 0:=by
        fin_cases h
        · exact (hEqual i).symm
        · rfl
      change (CenteredChart.axesCLM (fun i=>center
        (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ h k i)))).1=_ ∧
        Complex.arg (CenteredChart.axesCLM (fun i=>center
          (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ h k i)))).1.1-
        SourceCommonPhasePaths.relativePhase (CenteredChart.axesCLM (fun i=>center
          (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ h k i)))).1/2=0
      simpa only [hDensity] using hT

theorem exists_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∃Cr:ℝ,0<Cr ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ rn Cquiet ∧
      (∀n:ℕ,Bquiet*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*Bquiet)*Scales.ReferenceBox.width q L n<1/16) ∧
      CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn Cquiet Cr ∧
      AuxiliaryData q L sEnt u ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      InitialMeanData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      HierarchyQuietSelectedAdjacentLineC1.AdjacentLineCapability q L Bquiet δ c N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialAlignmentData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialComparisonData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT :=by
  obtain ⟨sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,hChooser⟩:=
    HierarchyQuietSelectedInitialAlignmentC1.exists_constants hq hCfr hStar0 hc hcmax ε hε
      hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,?_⟩
  intro Lrequest
  obtain ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hFamilies⟩:=hChooser Lrequest
  refine ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,?_⟩
  intro N
  obtain ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment⟩:=hFamilies N
  exact ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,
    initial_comparison_data pquiet u hQuiet.2.1 hLower hInitial hAlignment⟩


end EulerLean.Patch.HierarchyQuietSelectedInitialComparisonC1
