import EulerLean.Patch.HierarchySourceCurrentWeightedTotalBudgetC1
import EulerLean.Scales.ReferenceBoxSmall
import EulerLean.Patch.SourceQuietChartPaths

/-!
# Actual current weighted budget below the fixed paper allowance

Printed34--35,(4.9). ONE actual weighted total producer is retained.
The honest current preactivation clock and actual source-box coordinate
bound control the physical-zero contribution. A fixed reference box pays
its event integral through the ORIGINAL physical clock. Three existing
ALL-LATER decay estimates are selected after Cvar/B; no current budget,
Jpre cap, activation schedule or coordinate jet is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceCurrentWeightedAllowanceC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 SourceSaddleRateDifference
open HierarchySourceCurrentWeightedDefectC1 HierarchySourceCurrentWeightedTotalBudgetC1
open scoped ENNReal Topology

/-- Actual strict allowance conclusions only, never an ordinary input. -/
def AllowanceData (q L r Cpaper tin S B:ℝ) (n:ℕ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (Ω:ℝ→Plane→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let Sf:=(tin+τ*S)/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let V:=ClusterVarianceDynamics.exteriorField strength ν (velocity 0 τ d (fun t=>canonicalVelocity (Ω t)))
  let O:=fun v=>τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ v)
  (1/τ)*(∫t in 0..tin,|unstable q L n μ t|)≤1/16 ∧
    (B*Scales.ReferenceBox.width q L n)*S<1 ∧
    ∀z∈Icc (0:ℝ) Sf,
      SourceRotationBudget.total z r strength ν V O<Cpaper ∧
      ExtendedSourceRotationBudget.total z r strength ν V O<ENNReal.ofReal Cpaper

theorem exists_threshold : ∃C:ℝ,0<C ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
    ∀{q Cfr hStar sEnt CW cw:ℝ} (_hq:3≤q)
    (_hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (_hStar:0≤hStar) (_hEnt:0≤sEnt) (_hCW:0<CW) (_hcw:0<cw),
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∀(Cvar B c:ℝ),0≤Cvar→0≤B→0<c→c≤1/2→∀Lbase:ℝ,
    ∃Lsmall:ℝ,Lbase≤Lsmall ∧ ∀L:ℝ,Lsmall≤L→
    (∀n:ℕ,B*Scales.SourceErrorSmall.cost q L n<1) ∧
    (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*
      Scales.SourceErrorSmall.cost q L n<1) ∧
    (∀n:ℕ,(Ccoef*B)*Scales.ReferenceBox.width q L n<1/16) ∧
    ∀{H δ r tin S:ℝ} (_hH:0<H) (_hH1:H≤1) (_hL:Real.log 8≤L)
    (_hScale:Real.log 2≤3*Scales.alpha q*L) (_hδ:0<δ) (_hδmax:δ≤1/64)
    (_hr:0<r) (_hrmax:r≤1/16) {n N:ℕ} (_hnN:n≤N)
    (_hMargin:4*(Scales.d q L n*r)<δ*Scales.R L n)
    (_htin:0≤tin) (_hS:0≤S) (_hEnd:tin+Scales.tau q L n*S≤H)
    (_hPreClock:tin/Scales.tau q L n≤1)
    (Ω:Fin 2→ℝ→Plane→ℝ) (Ω0:Fin 2→Plane→ℝ) (X Y:Fin 2→ℝ→Plane→Plane)
    (_hflow:∀κ,Flow.IsInvertibleRegularLagrangianFlowOn H (fun t=>canonicalVelocity (Ω κ t)) (X κ) (Y κ))
    (_hΩtr:∀κ,Flow.ExactTransportOn H (Ω κ) (Ω0 κ) (X κ))
    (_hΩ1:∀κ,MemLp (Ω0 κ) 1 volume) (_hΩTop:∀κ,MemLp (Ω0 κ) ⊤ volume)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (_htr:∀κ,∀k≤N,∀i,Flow.ExactTransportOn H (μ κ k i) (μ0 κ k i) (X κ))
    (_hInit:∀κ,Ω0 κ=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength (μ0 κ))
    (_h1:∀κ,∀k≤N,∀i,MemLp (μ0 κ k i) 1 volume)
    (_hTop:∀κ,∀k≤N,∀i,MemLp (μ0 κ k i) ⊤ volume)
    (_hpos:∀κ,∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ0 κ k i x)
    (_hmass:∀κ,∀k≤N,∀i,(∫x:Plane,μ0 κ k i x)=1)
    (_hc:∀κ,∀k≤N,∀i,HasCompactSupport (μ0 κ k i))
    (_hμ:∀κ,∀k≤N,∀i,AEStronglyMeasurable (Function.uncurry (μ κ k i))
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane))),
    let b:=B*Scales.ReferenceBox.width q L n
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let Tend:=tin+τ*S
    let s0:=tin/τ
    let Sfull:=Tend/τ
    let Z:=fun κ=>TransportedCanonicalReference.reference H (Ω κ)
    let νfull:=fun κ=>SourceNormalizationExteriorC1.components 0 τ d (μ κ n)
    let νevent:=fun κ=>SourceNormalizationExteriorC1.components tin τ d (μ κ n)
    let Ae:=fun κ s=>action q L n (μ κ) (time tin τ s)
    let Ue:=fun κ s=>unstable q L n (μ κ) (time tin τ s)
    let Ve:=fun κ s=>stable q L n (μ κ) (time tin τ s)
    let Δ:=fun s=>Ue 1 s-Ue 0 s
    let a:=fun s=>effectiveRate (Ae 1 s,Ue 1 s,Ve 1 s) (Ae 0 s,Ue 0 s,Ve 0 s)
    let Vevent:=fun κ=>ClusterVarianceDynamics.exteriorField strength (νevent κ)
      (velocity tin τ d (fun t=>canonicalVelocity (Ω κ t)))
    let Wfull:=fun s=>(PrescribedExteriorTransport.sourceDefect strength (νfull 1)
      (ClusterVarianceDynamics.exteriorField strength (νfull 1)
        (velocity 0 τ d (fun t=>canonicalVelocity (Ω 1 t))))
      (SourceMeanCenter.center (νfull 1)) (deriv (SourceMeanCenter.center (νfull 1)))
      (fun v=>τ*SourceActionRotationC0.rotation τ d (μ 1 n) (time 0 τ v)) s:ℝ)
    let Jpre:=(1/τ)*(∫t in 0..tin,|unstable q L n (μ 1) t|)
    let Jstable:=∫v in 0..Sfull,|stable q L n (μ 1) (time 0 τ v)|
    let Xbudget:=HierarchySourceMidpointScaleC1.offsetConstant Cvar*
      Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q)
    let Ebudget:=4*Cvar*(8192+256)*(Scales.eta q L n)^2
    (∀κ,∀t∈Icc (0:ℝ) Tend,∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z κ t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ κ k i t x=0)→
    (∀t∈Ioo (0:ℝ) Tend,∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐy∂(volume:Measure Plane),μ 1 k l t y≠0→∀i∈Finset.univ.erase l,
        ∀ᵐx∂(volume:Measure Plane),μ 1 k i t x≠0→c*Scales.d q L k≤‖y-x‖)→
    (∀κ,∀t∈Icc (0:ℝ) Tend,axes q L n (μ κ) t∈SourceQuietChartClosure.sourceBox)→
    (∀κ,∀v∈Icc (0:ℝ) Sfull,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (centers (νfull κ) i v) r→νfull κ i v x=0)→
    (∀t∈Icc (0:ℝ) Tend,(∑i,variance (μ 1 n i t))≤4*Cvar*(Scales.a q L n)^2)→
    ∀Cinit:Plane,∀Uinit θinit:ℝ,|Uinit|≤1/16→
    (∀i,μ0 1 n i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (Cinit+d • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i))→
    ∀ε:ℝ,0<ε→
    (∀s∈Icc (0:ℝ) S,|Ue 0 s|≤b)→
    (∀s∈Icc (0:ℝ) S,s≤sEnt→|Δ s|≤2*hStar)→
    (∀s∈Icc sEnt S,(cw/2)*ε≤CurrentWeightedDifferenceIntegral.weight a s*Δ s ∧
      CurrentWeightedDifferenceIntegral.weight a s*Δ s≤2*CW*ε)→
    (sEnt≤S→Δ S≤hStar)→
    (((∀κ,AbsolutelyContinuousOnInterval (Ae κ) 0 S ∧ AbsolutelyContinuousOnInterval (Ue κ) 0 S ∧
      AbsolutelyContinuousOnInterval (Ve κ) 0 S) ∧
    AbsolutelyContinuousOnInterval Δ 0 S ∧ ContinuousOn a (Icc (0:ℝ) S) ∧
    Integrable a ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    (∀s∈Icc (0:ℝ) S,lambda/2≤a s) ∧
    (∀s∈Ioo (0:ℝ) S,HasDerivAt Δ (a s*Δ s+
      Ue 0 s*(coefficientV (Ae 1 s,Ue 1 s,Ve 1 s) (Ae 0 s,Ue 0 s,Ve 0 s)*(Ve 1 s-Ve 0 s)+
        coefficientA (Ae 1 s,Ue 1 s,Ve 1 s) (Ae 0 s,Ue 0 s,Ve 0 s)*(Ae 1 s-Ae 0 s))+
      HierarchySourceUnstableDifferenceC1.residual (Ae 1) (Ue 1) (Ve 1) s-
      HierarchySourceUnstableDifferenceC1.residual (Ae 0) (Ue 0) (Ve 0) s) s ∧
      |HierarchySourceUnstableDifferenceC1.residual (Ae 1) (Ue 1) (Ve 1) s|+
        |HierarchySourceUnstableDifferenceC1.residual (Ae 0) (Ue 0) (Ve 0) s|≤
        C*((‖offset q L n (μ 1) (time tin τ s)‖^2+τ*Scales.h L^Scales.beta q+
          (8192+SourceExteriorNormIdentification.hessianNorm (2*r) (centers (νevent 1)) (Vevent 1) s)*
            (∑i,variance (νevent 1 i s)))+
          (‖offset q L n (μ 0) (time tin τ s)‖^2+τ*Scales.h L^Scales.beta q+
          (8192+SourceExteriorNormIdentification.hessianNorm (2*r) (centers (νevent 0)) (Vevent 0) s)*
            (∑i,variance (νevent 0 i s))))) ∧
    Integrable (fun s=>|Ue 1 s|) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    (S<sEnt→(∫s in 0..S,|Ue 1 s|)≤b*S+2*hStar*S) ∧
    (sEnt≤S→(∫s in 0..S,|Ue 1 s|)≤b*S+2*hStar*sEnt+4*CW*hStar/(cw*(lambda/2))) ∧
    (∀σ∈Icc (0:ℝ) S,
      (∫v in 0..s0+σ,|unstable q L n (μ 1) (time 0 τ v)|)=Jpre+(∫s in 0..σ,|Ue 1 s|)) ∧
    (∀Mpre:ℝ,(∀t∈Icc (0:ℝ) tin,|unstable q L n (μ 1) t|≤Mpre)→Jpre≤Mpre*s0) ∧
    (∀s∈Icc (0:ℝ) S,0≤s0+s ∧ s0+s=time tin τ s/τ) ∧
    RawData q L r Cvar Tend n (μ 1) (Ω 1) ∧
    (∀z∈Icc (0:ℝ) Sfull,(∫v in 0..z,Wfull v)≤HierarchySourceDefectBoundC1.shapeConstant*
      (Jpre+b*S+2*hStar*sEnt+4*CW*hStar/(cw*(lambda/2))+Jstable+Xbudget)+
        256*Scales.h L^Scales.beta q*Tend+Ebudget/τ)) ∧ BudgetData q L r Cvar c tin S sEnt cw CW hStar b n (μ 1) (Ω 1)) ∧
    AllowanceData q L r Cpaper tin S B n (μ 1) (Ω 1) :=by
  obtain ⟨C,hC,Ccoef,hCcoef,hGiven⟩:=HierarchySourceCurrentWeightedTotalBudgetC1.bound
  refine ⟨C,hC,Ccoef,hCcoef,?_⟩
  intro q Cfr hStar sEnt CW cw hq hCfr hStar0 hEnt hCW hcw
  dsimp only
  let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
  intro Cvar B c hCvar hB hcsep hcsepmax Lbase
  have hCoef0:0≤Ccoef:=(by norm_num : (0:ℝ)≤1).trans hCcoef
  have hRem0:=HierarchySourceBudgetSmallC1.remainderCoefficient_nonneg hCvar hcsep
  have hLate:∀ᶠL:ℝ in atTop,0<L ∧
      (∀n:ℕ,B*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*B)*Scales.ReferenceBox.width q L n<1/16):=by
    filter_upwards [Scales.SourceErrorSmall.eventually_all_small hq hB (by norm_num : (0:ℝ)<1),
      Scales.SourceErrorSmall.eventually_all_small hq hRem0 (by norm_num : (0:ℝ)<1),
      Scales.ReferenceBox.eventually_all_small hq (mul_nonneg hCoef0 hB) (by norm_num : (0:ℝ)<1/16)]
      with L hRef hRem hWidth
    exact ⟨hRef.1,hRef.2,hRem.2,hWidth.2⟩
  obtain ⟨LA,hLA⟩:=Filter.eventually_atTop.mp hLate
  refine ⟨max Lbase LA,le_max_left _ _,?_⟩
  intro L hLarge
  have hNum:=hLA L ((le_max_right Lbase LA).trans hLarge)
  refine ⟨hNum.2.1,hNum.2.2.1,hNum.2.2.2,?_⟩
  intro H δ r tin S hH hH1 hL hScale hδ hδmax hr hrmax n N hnN hMargin htin hS hEnd hPreClock
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hpos hmass hc hμ
  let b:=B*Scales.ReferenceBox.width q L n
  let τ:=Scales.tau q L n
  let Tend:=tin+τ*S
  let Sf:=Tend/τ
  let d:=Scales.d q L n
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ 1 n)
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν (velocity 0 τ d (fun t=>canonicalVelocity (Ω 1 t)))
  let O:=fun v=>τ*SourceActionRotationC0.rotation τ d (μ 1 n) (time 0 τ v)
  intro hcarrier hSame hbox hSupp hVariance Cinit Uinit θinit hUinit hDisk ε hε
    hQuiet hEntrance hWeighted hTerminal
  have hCoef:Ccoef*b≤1/16:=by
    simpa only [b,mul_assoc] using (hNum.2.2.2 n).le
  have hP:=hGiven c hcsep hcsepmax hH hH1 hq hL hScale hδ hδmax hr hrmax hCvar
    hnN hMargin htin hS hEnd Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hpos hmass hc hμ
    hcarrier hSame hbox hSupp hVariance Cinit Uinit θinit hUinit hDisk
    sEnt cw CW ε hStar b hEnt hcw hCW hε hStar0 hQuiet hCoef hEntrance hWeighted hTerminal
  refine ⟨hP,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hMpre,_,_,_⟩:=hP.1
  have hτ:0<τ:=Scales.tau_pos q L n
  have hPre (t:ℝ) (ht:t∈Icc (0:ℝ) tin):|unstable q L n (μ 1) t|≤1/16:=by
    have htEnd:t∈Icc (0:ℝ) Tend:=⟨ht.1,ht.2.trans (le_add_of_nonneg_right (mul_nonneg hτ.le hS))⟩
    exact (SourceQuietChartPaths.coordinates (hbox 1 t htEnd)).2.2.2.1
  have hJpre:(1/τ)*(∫t in 0..tin,|unstable q L n (μ 1) t|)≤1/16:=by
    have hh:=(hMpre (1/16) hPre).trans (mul_le_mul_of_nonneg_left hPreClock (by norm_num : (0:ℝ)≤1/16))
    simpa only [mul_one] using hh
  have hx:0≤Scales.h L^Scales.beta q:=(Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hy:0≤(Scales.eta q L n)^2/τ:=div_nonneg (sq_nonneg _) hτ.le
  have hw:0≤Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q):=
    mul_nonneg (Real.rpow_pos_of_pos (Scales.h_pos L) _).le (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le
  have hCost:Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ≤Scales.SourceErrorSmall.cost q L n:=
    le_add_of_nonneg_right hw
  have hWidth:Scales.ReferenceBox.width q L n=τ*(Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ):=by
    change τ*Scales.h L^Scales.beta q+(Scales.eta q L n)^2=τ*(Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)
    rw [mul_add,mul_div_cancel₀ _ hτ.ne']
  have hClock:τ*S≤1:=(le_add_of_nonneg_left htin).trans (hEnd.trans hH1)
  have hbS:b*S<1:=by
    calc
      b*S=B*(Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*(τ*S):=by
        dsimp only [b]
        rw [hWidth]
        ac_rfl
      _ ≤B*(Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ):=by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hClock (mul_nonneg hB (add_nonneg hx hy))
      _ ≤B*Scales.SourceErrorSmall.cost q L n:=mul_le_mul_of_nonneg_left hCost hB
      _ <1:=hNum.2.1 n
  change (1/τ)*(∫t in 0..tin,|unstable q L n (μ 1) t|)≤1/16 ∧ b*S<1 ∧
    ∀z∈Icc (0:ℝ) Sf,SourceRotationBudget.total z r strength ν Vn O<Cpaper ∧
      ExtendedSourceRotationBudget.total z r strength ν Vn O<ENNReal.ofReal Cpaper
  refine ⟨hJpre,hbS,?_⟩
  have hF:0≤HierarchySourceDefectBoundC1.shapeConstant:=
    (by norm_num : (0:ℝ)≤1).trans HierarchySourceDefectBoundC1.one_le_shapeConstant
  have hFr:HierarchySourceDefectBoundC1.shapeConstant≤Cfr:=(le_max_right _ _).trans hCfr
  have hFr0:0≤Cfr:=((by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)).trans hCfr
  have hLambda:0<lambda:=lambda_pos
  let phase:=2*hStar*sEnt+4*CW*hStar/(cw*(lambda/2))
  have hPhase:0≤phase:=by dsimp only [phase];positivity
  have hPaperEq:Cpaper=10+Cfr*(2+phase):=by
    simp only [Cpaper,HierarchySourceBudgetSmallC1.sourceAllowance,phase,add_assoc]
  have hCap0:0<Cpaper:=by
    rw [hPaperEq]
    positivity
  have hJ:(1/τ)*(∫t in 0..tin,|unstable q L n (μ 1) t|)+b*S+phase≤2+phase:=by
    linarith only [hJpre,hbS]
  intro z hz
  have hAt:=hP.2.2.2 z hz
  have hBound:SourceRotationBudget.total z r strength ν Vn O≤2+
      HierarchySourceDefectBoundC1.shapeConstant*
        ((1/τ)*(∫t in 0..tin,|unstable q L n (μ 1) t|)+b*S+phase)+
      HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n:=by
    simpa only [phase,add_assoc] using hAt.2.2.2
  have hShape:=mul_le_mul_of_nonneg_left hJ hF
  have hRem:=hNum.2.2.1 n
  have hStrict:SourceRotationBudget.total z r strength ν Vn O<3+
      HierarchySourceDefectBoundC1.shapeConstant*(2+phase):=by
    linarith only [hBound,hShape,hRem]
  have hCap:3+HierarchySourceDefectBoundC1.shapeConstant*(2+phase)<Cpaper:=by
    have hh:=mul_le_mul_of_nonneg_right hFr (show 0≤2+phase by positivity)
    rw [hPaperEq]
    linarith only [hh]
  have ht:=hStrict.trans hCap
  refine ⟨ht,?_⟩
  rw [hAt.2.2.1]
  exact (ENNReal.ofReal_lt_ofReal_iff hCap0).mpr ht

end EulerLean.Patch.HierarchySourceCurrentWeightedAllowanceC1
