import EulerLean.Patch.HierarchyQuietSelectedAdjacentLineC1
import EulerLean.Patch.HierarchyAlignedPositions
import EulerLean.Patch.SourceCommonPhaseReconstruction

/-! Actual physical-zero matching and quiet initial phase in the SAME
selected family. Source48,56,69. One L precedes every cutoff and angle. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedInitialAlignmentC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open QuietHierarchyEulerParameterFamily CorrectedEnergyStatic
open ReceiverShootingPhaseInterval (mStar psiMinus psiPlus cw CW)
open ReceiverCoefficient SignedCoefficient
open scoped ENNReal Topology

/-- OUTPUT only: actual initial means, centered lower matching and the quiet real anchor. -/
def InitialAlignmentData (q L B:ℝ) (N:ℕ) (p:Parameters q L B N) (u:ℝ→VortexState)
    {hq₁:1<q} (e:∀ψ:ℝ,LagrangianEulerEvolution q hq₁
      (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:Fin 2→ℝ,
    let μ:=fun h m i=>TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e (ψ h) m i 0
    let b:=fun h m i=>center (μ h m i)
    (∀h m,m≤N→HierarchyAlignedPositions.center b h m=(Scales.R L m:Plane)) ∧
    (∀n≤N,∀k≤N,HierarchyAlignedPositions.alignedCenterDifference L b n k=0) ∧
    ∀k:Fin (N+1),(k:ℕ)<N→
      (∀h i,HierarchyAlignedPositions.normalizedPosition q L b h k i=
        CenteredGeometry.configuration 1 (p.val k) 0 0 0 i) ∧
      (HierarchyAlignedPositions.normalizedPosition q L b 0 k-
        HierarchyAlignedPositions.normalizedPosition q L b 1 k=0) ∧
      ∀h,
        let axes:=CenteredChart.axesCLM (fun i=>center
          (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ h k i)))
        axes.1=Reconstruction.fromSaddle 1 (p.val k) 0 0 ∧
        Complex.arg axes.1.1-SourceCommonPhasePaths.relativePhase axes.1/2=0

private theorem initial_alignment_data {q L B:ℝ} {N:ℕ} {hq₁:1<q}
    (p:Parameters q L B N) (u:ℝ→VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq₁
      (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hb:∀m:ℕ,B*Scales.ReferenceBox.width q L m<1/16)
    (hInitial:InitialMeanData q L B N p u e):InitialAlignmentData q L B N p u e:=by
  classical
  intro ψ
  dsimp only
  let μ:=fun h m i=>TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e (ψ h) m i 0
  let b:=fun h m i=>center (μ h m i)
  have hMean (h:Fin 2) (m:ℕ) (hm:m≤N):
      HierarchyAlignedPositions.center b h m=(Scales.R L m:Plane):=by
    exact (hInitial (ψ h) ⟨m,Nat.lt_succ_of_le hm⟩).2.2.2.1
  refine ⟨hMean,?_,?_⟩
  · intro n hn k hk
    change HierarchyAlignedPositions.alignedCenterDifference L b n k=0
    simp only [HierarchyAlignedPositions.alignedCenterDifference,
      HierarchyAlignedPositions.centerDifference,hMean 0 k hk,hMean 1 k hk,
      hMean 0 n hn,hMean 1 n hn,sub_self,smul_zero]
  · intro k hk
    have hCenter (h:Fin 2) (i:Fin 4):b h k i=(Scales.R L k:Plane)+Scales.d q L k •
        CenteredGeometry.configuration 1 (p.val k) 0 0 0 i:=by
      simpa only [if_neg hk.ne] using ((hInitial (ψ h) k).2.2.1 i).2.2.1
    have hY (h:Fin 2) (i:Fin 4):HierarchyAlignedPositions.normalizedPosition q L b h k i=
        CenteredGeometry.configuration 1 (p.val k) 0 0 0 i:=by
      rw [HierarchyAlignedPositions.normalizedPosition,hMean h k hk.le,hCenter,
        add_sub_cancel_left,smul_smul,inv_mul_cancel₀ (Scales.d_pos q L k).ne',one_smul]
    refine ⟨hY,?_,?_⟩
    · funext i
      change HierarchyAlignedPositions.normalizedPosition q L b 0 k i-
        HierarchyAlignedPositions.normalizedPosition q L b 1 k i=0
      rw [hY,hY,sub_self]
    · intro h
      let a:=CenteredChart.axesCLM (fun i=>center
        (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ h k i)))
      have hcent (i:Fin 4):center
          (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ h k i))=
          (Scales.d q L k)⁻¹ • (Scales.R L k:Plane)+
            CenteredGeometry.configuration 1 (p.val k) 0 0 0 i:=by
        simpa only [if_neg hk.ne] using ((hInitial (ψ h) k).2.2.1 i).2.2.2
      have haxes:a.1=Reconstruction.fromSaddle 1 (p.val k) 0 0:=by
        apply Prod.ext
        · change (center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ h k 0))-
            center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ h k 1)))/2=_
          rw [hcent 0,hcent 1,add_sub_add_left_eq_sub]
          exact CenteredGeometry.points_positive_half_separation _ _ _
        · change (center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ h k 2))-
            center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ h k 3)))/2=_
          rw [hcent 2,hcent 3,add_sub_add_left_eq_sub]
          exact CenteredGeometry.points_negative_half_separation _ _ _
      refine ⟨haxes,?_⟩
      change Complex.arg a.1.1-SourceCommonPhasePaths.relativePhase a.1/2=0
      rw [haxes]
      exact SourceCommonPhaseReconstruction.quiet_anchor (by norm_num)
        ((p.property k).trans (hb k).le) (by norm_num)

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
      InitialAlignmentData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT :=by
  obtain ⟨sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,hChooser⟩:=
    HierarchyQuietSelectedAdjacentLineC1.exists_constants hq hCfr hStar0 hc hcmax ε hε
      hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,?_⟩
  intro Lrequest
  obtain ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hFamilies⟩:=hChooser Lrequest
  refine ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,?_⟩
  intro N
  obtain ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent⟩:=hFamilies N
  exact ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,
    initial_alignment_data pquiet u hNumeric.2.2.2.2.2.2.2.2.2.1 hInitial⟩

end EulerLean.Patch.HierarchyQuietSelectedInitialAlignmentC1
