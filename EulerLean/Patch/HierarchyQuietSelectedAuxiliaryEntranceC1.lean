import EulerLean.Patch.HierarchyQuietSelectedCurrentWeightedC1
import EulerLean.Vortex.ReceiverShootingPhaseInterval
import EulerLean.Scales.SourceComparisonShortClock

/-!
# One selected quiet/triggered history with the fixed auxiliary entrance

Printed17--22,38,59,69. The literal shooting interval and common entrance
precede the paper allowance and ONE shared technical/history producer.
Only the later small-r threshold uses that SAME selected outgoing orbit.
An existing all-later clock threshold precedes the retained cofinal chooser
LAST, so ONE L works before every cutoff/angle and retains all old data.
This auxiliary model is not identified with an Euler discrepancy or phase
path, and no variable-weight growth, crossing or activation is claimed.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedAuxiliaryEntranceC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open QuietHierarchyEulerParameterFamily
open ReceiverShootingPhaseInterval (mStar psiMinus psiPlus cw CW)
open ReceiverCoefficient SignedCoefficient
open scoped ENNReal Topology

/-- OUTPUT only: original dimensionless clocks and the actual isolated auxiliary forcing. -/
def AuxiliaryData (q L sEnt:ℝ) (u:ℝ→VortexState):Prop:=
  ∀n:ℕ,
    (Scales.sigma q L n)^2/(Scales.Gamma q L (n+1)/Scales.Gamma q L n)=Scales.timeRatio q L n ∧
    0<Scales.timeRatio q L n ∧
    ∀ψ∈Icc psiMinus psiPlus,∀s:ℝ,sEnt≤s→
      IntervalIntegrable (fun t=>Real.exp (-lambda*t)*actualForcing u (Scales.timeRatio q L n) ψ t) volume 0 s ∧
      |(∫t in 0..s,Real.exp (-lambda*t)*actualForcing u (Scales.timeRatio q L n) ψ t)-H ψ|≤mStar/16 ∧
      cw≤(∫t in 0..s,Real.exp (-lambda*t)*actualForcing u (Scales.timeRatio q L n) ψ t) ∧
      (∫t in 0..s,Real.exp (-lambda*t)*actualForcing u (Scales.timeRatio q L n) ψ t)≤CW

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
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT :=by
  obtain ⟨sEnt,hEnt,hAux⟩:=ReceiverShootingPhaseInterval.exists_auxiliary_entrance
  refine ⟨sEnt,hEnt,?_⟩
  dsimp only
  have hCW:0<CW:=by norm_num [CW]
  have hcw:0<cw:=ReceiverShootingPhaseInterval.coefficient_constants.1
  obtain ⟨ηQuiet,hηQuiet,hηQuiet1,C,hC,hTechnical,Rpair,hRp,hRrn,hRap,
    δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,K,hK,a,ha,u,C₀,hC₀,hSelected,
    Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,Cr,hCr,Ccoef,hCcoef,hChooser⟩:=
    HierarchyQuietSelectedCurrentWeightedC1.exists_constants hq hCfr hStar0 hEnt.le hCW hcw
      hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  obtain ⟨r₀,hr₀,hActual⟩:=hAux u a K ha hK
    (fun t ht=>(hSelected.1 t ht).2) (fun t ht=>(hSelected.1 t ht).1)
    hSelected.2.1 hSelected.2.2.1 hSelected.2.2.2.1 hSelected.2.2.2.2.1
    hSelected.2.2.2.2.2.1 hSelected.2.2.2.2.2.2.1
  obtain ⟨Lratio,hRatioLater⟩:=eventually_atTop.mp
    (Scales.SourceComparisonShortClock.eventually_finite_schedule
      (Csched:=1) hq (by norm_num) hr₀)
  refine ⟨ηQuiet,hηQuiet,hηQuiet1,C,hC,hTechnical,Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,
    ηPair,hηP,hηP1,hηPR,Cpair,hCpair,K,hK,a,ha,u,C₀,hC₀,hSelected,
    Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,Cr,hCr,Ccoef,hCcoef,?_⟩
  intro Lrequest
  obtain ⟨L,hLower,hNumerical,hGeneric,hCost,hRem,hWidth,hCapability,hFamilies⟩:=
    hChooser (max Lrequest Lratio)
  have hLratio:Lratio≤L:=(le_max_right Lrequest Lratio).trans ((le_max_right Ltop _).trans hLower)
  have hClock:=hRatioLater L hLratio
  have hRequest:max Ltop Lrequest≤L:=max_le ((le_max_left _ _).trans hLower)
    ((le_max_left Lrequest Lratio).trans ((le_max_right Ltop _).trans hLower))
  refine ⟨L,hRequest,hNumerical,hGeneric,hCost,hRem,hWidth,hCapability,?_,hFamilies⟩
  intro n
  have hRatio:(Scales.sigma q L n)^2/(Scales.Gamma q L (n+1)/Scales.Gamma q L n)=
      Scales.timeRatio q L n:=by
    dsimp only [Scales.sigma,Scales.timeRatio,Scales.tau]
    field_simp [(Scales.d_pos q L n).ne',(Scales.Gamma_pos q L n).ne',
      (Scales.Gamma_pos q L (n+1)).ne']
  have hEll:0≤Scales.ell q L (n+1):=Scales.ell_nonneg hq hClock.1 (n+1)
  have hSchedule:Scales.tau q L (n+1)≤
      1*(∑j∈Finset.Icc (n+1) (n+1),Scales.tau q L j*(1+Scales.ell q L j)):=by
    simpa only [Finset.Icc_self,Finset.sum_singleton,one_mul] using
      le_mul_of_one_le_right (Scales.tau_pos q L (n+1)).le (by linarith only [hEll])
  have hSmall:Scales.timeRatio q L n<r₀:=hClock.2.2 n (n+1) (n+1) (Nat.lt_succ_self n)
    (Scales.tau q L (n+1)) (Scales.tau_pos q L (n+1)).le hSchedule
  refine ⟨hRatio,Scales.timeRatio_pos q L n,?_⟩
  intro ψ hψ s hs
  exact hActual ψ hψ (Scales.timeRatio q L n) (Scales.timeRatio_pos q L n) hSmall.le s hs

end EulerLean.Patch.HierarchyQuietSelectedAuxiliaryEntranceC1
