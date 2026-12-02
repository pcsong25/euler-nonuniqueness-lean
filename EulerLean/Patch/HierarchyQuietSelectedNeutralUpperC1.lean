import EulerLean.Patch.HierarchyQuietSelectedScaledPhaseC1
import EulerLean.Patch.SourceBoxNeutralCost
import EulerLean.Patch.HierarchySourceBoxImpulseGrowthC1
import EulerLean.Patch.HierarchyUpperPhaseProjectionC1
import EulerLean.Scales.HierarchyNeutralTailEnvelope

/-! The SAME selected quiet history has original-zero sharp impulse and
both-pair neutral-cost envelopes, hence an actual OWN-upper phase bound.
No triggered stage coverage or new selector is asserted. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedNeutralUpperC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily HierarchyQuietSelectedGlobalPhaseC1
open HierarchyQuietSelectedGlobalPhaseResidualC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology

def impulseConstant:ℝ:=13312*Real.exp 64
def costConstant:ℝ:=52
def envelopeCoefficient:ℝ:=192*impulseConstant+1536*costConstant
def phaseEnvelope (Cupper:ℝ):ℝ:=max 1 (Cupper*envelopeCoefficient)

def impulse (q L:ℝ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (j:ℕ) (t:ℝ):Plane:=
  ∫x:Plane,ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ j i t) x • x

def groupedCost (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (j:ℕ) (t:ℝ):ℝ:=
  let b:=fun i=>center (μ j i t)
  let c:=SourceRigidResidual.mean b
  ‖GeneralPairs.d₁ b‖*(‖GeneralPairs.m₁ b-c‖+‖GeneralPairs.d₁ b‖)+
    ‖GeneralPairs.d₂ b‖*(‖GeneralPairs.m₂ b-c‖+‖GeneralPairs.d₂ b‖)+∑i:Fin 4,variance (μ j i t)

/-- OUTPUT only: every actual quiet donor, with no previous radius at j=0. -/
def NeutralData (q L:ℝ) (N:ℕ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  ∀j:ℕ,j≤N→impulse q L μ j 0=0 ∧ ∀t∈Icc (0:ℝ) 1,
    (∀i,Integrable (fun x:Plane=>μ j i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ j i t) x • x) volume ∧
      center (density (Scales.d q L j) 1 (μ j i t))=(Scales.d q L j)⁻¹ • center (μ j i t) ∧
      Integrable (fun x:Plane=>μ j i t x*‖x-center (μ j i t)‖^2) volume ∧
      0≤variance (μ j i t) ∧ variance (μ j i t)≤(Scales.d q L j)^2) ∧
    0≤groupedCost μ j t ∧ groupedCost μ j t≤costConstant*(Scales.d q L j)^2 ∧
    (0<j→‖impulse q L μ j t‖≤ impulseConstant*Scales.h L^Scales.beta q*
      Scales.R L (j-1)^(Scales.nu q-3)*
      (Scales.Gamma q L j*(Scales.d q L j)^2*t+(Scales.Gamma q L j)^2*t^2))

/-- OUTPUT only: actual OWN upper fields, with the original physical age. -/
def UpperData (q L _δ Cupper Cproj:ℝ) (N:ℕ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  ∀n:ℕ,n≤N→∀t∈Icc (0:ℝ) 1,
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let R:=Scales.R L n
    let b:=fun i=>center (μ n i t)
    let c:=SourceRigidResidual.mean b
    let ν:=fun i=>density d 1 (μ n i t)
    let m:=SourceRigidResidual.mean (fun i=>center (ν i))
    let J:=Finset.Ico (n+1) (N+1)
    let M1:=16*(τ/R^3)*(∑j∈J,‖impulse q L μ j t‖)+
      96*(τ/R^4)*(∑j∈J,Scales.Gamma q L j*groupedCost μ j t)
    let M2:=96*(τ/R^3)*(∑j∈J,‖impulse q L μ j t‖)+
      768*(τ/R^4)*(∑j∈J,Scales.Gamma q L j*groupedCost μ j t)
    let U:=HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
    (∀i,Integrable (fun x:Plane=>μ n i t x • x) volume ∧
      Integrable (fun x:Plane=>ν i x • x) volume ∧ center (ν i)=d⁻¹ • b i) ∧
    m=d⁻¹ • c ∧
    (∀x∈Metric.closedBall c (2*d),ContDiffAt ℝ 2 U x ∧
      HasFDerivAt U (fderiv ℝ U x) x ∧
      HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) x) x ∧
      τ*‖fderiv ℝ U x‖≤M1 ∧ (τ*R)*‖fderiv ℝ (fderiv ℝ U) x‖≤M2) ∧
    0≤M1 ∧ 0≤M2 ∧ HierarchyUpperMeanAffineC1.TaylorData Cproj d τ R M1 M2 U c ∧
    (∀tin s:ℝ,time tin τ s=t→HierarchyNormalizedRemoteSplit.centered tin τ d
      (HierarchyNormalizedRemoteSplit.upper q L N n strength μ) s m=
        fun z:Plane=>(τ/d) • (U (c+d • z)-U c)) ∧
    HierarchyUpperPhaseProjectionC1.PhaseData Cupper d τ R M1 M2 U c ∧
    M1≤envelopeCoefficient*Scales.epsilon q L n*(1+t/τ)^4 ∧
    M2≤envelopeCoefficient*Scales.epsilon q L n*(1+t/τ)^4 ∧
    ∀p:FullChartSmooth.Parameters,p.1∈smallSaddleBox→‖p.2.2‖≤1/16→
      |SourcePhaseProjection.projected p (fun z:Plane=>(τ/d) • (U (c+d • z)-U c))|≤
        Scales.epsilon q L n*phaseEnvelope Cupper*(1+t/τ)^4

private theorem exists_quiet_bound : ∃Cupper>0,∃Cproj>0,
    ∀ {q L B δ r C ε η : ℝ} {N : ℕ} {hq0 : 1 < q}, 3 ≤ q → 0 < δ → δ ≤ 1/64 → 0 < r → r ≤ 1 →
    ∀degrees:Finset ℕ,QuietNumericalData q L B ε δ r η (2*C) degrees→
    ∀{e:∀p:Parameters q L B N,LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
      {pquiet:Parameters q L B N},QuietData q L B δ r C N e pquiet→
    NeutralData q L N (QuietHierarchyInitialCarrier.tag e pquiet) ∧
      UpperData q L δ Cupper Cproj N (QuietHierarchyInitialCarrier.tag e pquiet):=by
  obtain ⟨Cupper,hCupper,Cproj,hCproj,hUpper⟩:=HierarchyUpperPhaseProjectionC1.exists_bound
  refine ⟨Cupper,hCupper,Cproj,hCproj,?_⟩
  intro q L B δ r C ε η N hq0 hq hδ hδmax hr hrmax degrees hNumeric e pquiet hQuiet
  classical
  have hL:=hNumeric.1
  have hScale:=hNumeric.2.1
  have hTag:=hQuiet.2.1
  have hPrefix:=hQuiet.2.2.2.2.2.2.2.2.1
  have hData:=hQuiet.2.2.2.2.2.2.2.2.2.2
  let μ:=QuietHierarchyInitialCarrier.tag e pquiet
  let μ0:=QuietHierarchyInitialCarrier.initialTag q L B pquiet
  let F:=IntervalContinuousFlow.forward 1 (fun s=>canonicalVelocity ((e pquiet).vorticity s))
  let Z:=TransportedCanonicalReference.reference 1 (e pquiet).vorticity
  have hProps:=QuietHierarchyFiniteTagDataC1.properties hTag hPrefix pquiet
  have hflow:=hProps.1
  have hΩtr:=hProps.2.1
  have hΩ1:=hProps.2.2.1
  have hΩTop:=hProps.2.2.2.1
  have hInit:=hProps.2.2.2.2.1
  have htr:=hProps.2.2.2.2.2.1
  have hTags:=hProps.2.2.2.2.2.2.1
  have hInitAE:(QuietHierarchyEulerParameterFamily.initial q L B pquiet)=ᵐ[volume]
      HierarchyVelocitySplitting.density q L N strength μ0:=Eventually.of_forall fun x=>congrFun hInit x
  have hRegular (k:Fin (N+1)):=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L k)
    hflow hΩtr hΩ1 hΩTop (μ k) (μ0 k) (htr k)
    (fun i=>(hTags k (Nat.le_of_lt_succ k.isLt) i).1)
    (fun i=>(hTags k (Nat.le_of_lt_succ k.isLt) i).2.1)
    (fun i=>(hTags k (Nat.le_of_lt_succ k.isLt) i).2.2.1)
    (fun i=>(hTags k (Nat.le_of_lt_succ k.isLt) i).2.2.2.1)
    (fun i=>(hTags k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.1)
    (fun i=>(hTags k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.2) (Scales.R L k:Plane)
  have hMacro:∀t∈Icc (0:ℝ) 1,∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t x=0:=by
    intro t ht j hj i
    let k:Fin (N+1):=⟨j,Nat.lt_succ_of_le hj⟩
    exact (((hRegular k).2.2.2.2.2.1 t ht (δ*Scales.R L j)
      (mul_nonneg hδ.le (Scales.R_pos L j).le)).mp (hData t ht k).2.2.1.le) i
  have hCore:∀t∈Icc (0:ℝ) 1,∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (center (μ j i t)) (Scales.d q L j)→μ j i t x=0:=by
    intro t ht j hj i
    let k:Fin (N+1):=⟨j,Nat.lt_succ_of_le hj⟩
    have hRadius:SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ k)) t≤Scales.d q L j:=
      (hData t ht k).2.1.le.trans (by
        apply mul_le_of_le_one_right (Scales.d_pos q L j).le
        linarith only [hrmax])
    exact (((hRegular k).2.2.2.2.1 t ht (Scales.d q L j) (Scales.d_pos q L j).le).mp hRadius) i
  have hChart (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (j:ℕ) (hj:j≤N):
      ∃a:FullChartSmooth.Parameters,a.1∈smallSaddleBox ∧ ‖a.2.2‖≤1/16 ∧
        CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ j i t)))=FullChartSmooth.inverseTuple a:=by
    have hb : CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ j i t)))∈
        SourceQuietChartClosure.sourceBox:=interior_subset (hData t ht ⟨j,Nat.lt_succ_of_le hj⟩).1
    exact hb
  have hNow1 (j:ℕ) (hj:j≤N) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (i:Fin 4):MemLp (μ j i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j i) (hTags j hj i).1 t ht).1
  have hNowTop (j:ℕ) (hj:j≤N) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (i:Fin 4):MemLp (μ j i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j i) (hTags j hj i).2.1 t ht).1
  have hProb (j:ℕ) (hj:j≤N) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr j i t ht) (memLp_one_iff_integrable.mp (hTags j hj i).1) (hTags j hj i).2.2.1
  have hCost (j:ℕ) (hj:j≤N) (t:ℝ) (ht:t∈Icc (0:ℝ) 1):=
    SourceBoxNeutralCost.bound (Scales.d_pos q L j) (fun i=>μ j i t)
      (hNow1 j hj t ht) (hNowTop j hj t ht) (fun i=>(hProb j hj t ht i).2.1)
      (fun i=>(hProb j hj t ht i).2.2.trans (hTags j hj i).2.2.2.1)
      (hCore t ht j hj) (hChart t ht j hj)
  have hZero (j:ℕ) (hj:j≤N):impulse q L μ j 0=0:=by
    have hh:=(HierarchySourceInitialImpulse.quiet hTag pquiet ⟨j,Nat.lt_succ_of_le hj⟩).2.2
    simpa only [impulse,μ,QuietHierarchyInitialCarrier.tag,dif_pos hj,QuietHierarchyEulerParameterFamily.radii,Fin.eta] using hh
  have hImpulse (j:ℕ) (hj:j≤N) (hj0:0<j) (t:ℝ) (ht:t∈Icc (0:ℝ) 1):
      ‖impulse q L μ j t‖≤ impulseConstant*Scales.h L^Scales.beta q*Scales.R L (j-1)^(Scales.nu q-3)*
        (Scales.Gamma q L j*(Scales.d q L j)^2*t+(Scales.Gamma q L j)^2*t^2):=by
    obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj0)
    have hg:=HierarchySourceBoxImpulseGrowthC1.bound zero_lt_one hq hL hScale hδ hδmax hj
      hflow hΩtr hΩ1 hΩTop μ μ0 (fun k _ i=>htr k i) hInitAE
      (fun k hk i=>(hTags k hk i).1) (fun k hk i=>(hTags k hk i).2.1)
      (fun k hk i=>(hTags k hk i).2.2.1) (fun k hk i=>(hTags k hk i).2.2.2.1)
      (fun i=>(hTags (m+1) hj i).2.2.2.2.1) (fun i=>(hTags (m+1) hj i).2.2.2.2.2)
      Z hMacro (fun v hv=>hCore v hv (m+1) hj) (fun v hv=>hChart v hv (m+1) hj)
    have hGrowth:=hg.2.2.2.2.2.2.2.2 t ht
    change ‖impulse q L μ (m+1) t‖≤(‖impulse q L μ (m+1) 0‖+
      52*(256*Scales.h L^Scales.beta q*Scales.R L m^(Scales.nu q-3))*
        Scales.Gamma q L (m+1)*(Scales.d q L (m+1))^2*t)*Real.exp ((64*Scales.h L^Scales.beta q)*t) at hGrowth
    rw [hZero (m+1) hj,norm_zero,zero_add] at hGrowth
    have hhb:Scales.h L^Scales.beta q≤1:=by
      rw [Scales.h,←Real.exp_mul,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Scales.L_pos_of_log_eight_le hL).le) (Scales.beta_pos hq).le
    have hExp:Real.exp ((64*Scales.h L^Scales.beta q)*t)≤Real.exp 64:=by
      apply Real.exp_le_exp.mpr
      calc
        _≤(64*1)*t:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhb (by norm_num)) ht.1
        _≤64:=by linarith only [ht.2]
    have hΓ:=Scales.Gamma_pos q L (m+1)
    have hhPos:=Real.rpow_pos_of_pos (Scales.h_pos L) (Scales.beta q)
    have hRPos:=Real.rpow_pos_of_pos (Scales.R_pos L m) (Scales.nu q-3)
    have ht0:=ht.1
    have hLinear:‖impulse q L μ (m+1) t‖≤ impulseConstant*Scales.h L^Scales.beta q*
        Scales.R L m^(Scales.nu q-3)*(Scales.Gamma q L (m+1)*(Scales.d q L (m+1))^2*t):=by
      refine (hGrowth.trans (mul_le_mul_of_nonneg_left hExp (by positivity))).trans_eq ?_
      dsimp only [impulseConstant];ring
    simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel] using hLinear.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by
        dsimp only [impulseConstant];positivity))
  have hNeutral:NeutralData q L N μ:=by
    intro j hj
    refine ⟨hZero j hj,?_⟩
    intro t ht
    have hC:=hCost j hj t ht
    exact ⟨hC.1,hC.2.2.2.2.2.2.1,hC.2.2.2.2.2.2.2,fun hj0=>hImpulse j hj hj0 t ht⟩
  refine ⟨hNeutral,?_⟩
  intro n hn t ht
  have hSize:2*Scales.d q L n≤δ*Scales.R L n:=by
    have hStatic:=hNumeric.2.2.2.2.2.2.2.2.2.2.1 n
    have ha:0<Scales.a q L n:=Scales.a_pos q L n
    have hδR:0≤δ*Scales.R L n:=mul_nonneg hδ.le (Scales.R_pos L n).le
    linarith only [hStatic,ha,hδR]
  have hu:=hUpper hL hδ.le hδmax hn hflow μ μ0 (fun k _ i=>htr k i)
    (fun k hk i=>(hTags k hk i).1) (fun k hk i=>(hTags k hk i).2.1)
    (fun k hk i=>(hTags k hk i).2.2.1) (fun k hk i=>(hTags k hk i).2.2.2.1)
    t ht (Z t) (hMacro t ht) hSize
  have hEnvelope:=Scales.HierarchyNeutralTailEnvelope.upper_bound hq hL
    (show 0≤ impulseConstant by dsimp only [impulseConstant];positivity)
    (show 0≤costConstant by norm_num [costConstant]) ht.1 n N
    (fun j=>‖impulse q L μ j t‖) (fun j=>groupedCost μ j t)
    (fun j hj=>hImpulse j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)
      (lt_of_lt_of_le (Nat.zero_lt_succ n) (Finset.mem_Ico.mp hj).1) t ht)
    (fun j hj=>((hNeutral j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)).2 t ht).2.2.1.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (Scales.Gamma_pos q L j).le ht.1)) (by norm_num [costConstant])))
  dsimp only [UpperData]
  refine ⟨fun i=>⟨(hu.1 i).1,(hu.1 i).2.1,(hu.1 i).2.2.1⟩,hu.2.2.1,hu.2.2.2.1,
    hu.2.2.2.2.1,hu.2.2.2.2.2.1,hu.2.2.2.2.2.2.1,hu.2.2.2.2.2.2.2.1,
    hu.2.2.2.2.2.2.2.2,
    (by simpa only [envelopeCoefficient,mul_assoc] using hEnvelope.1),
    (by simpa only [envelopeCoefficient,mul_assoc] using hEnvelope.2),?_⟩
  intro p hp hξ
  have hP:=(hu.2.2.2.2.2.2.2.2 p hp hξ).1
  have hPay:Cupper*envelopeCoefficient≤phaseEnvelope Cupper:=le_max_right _ _
  calc
    _≤Cupper*(16*(Scales.tau q L n/(Scales.R L n)^3)*
        (∑j∈Finset.Ico (n+1) (N+1),‖impulse q L μ j t‖)+
      96*(Scales.tau q L n/(Scales.R L n)^4)*
        (∑j∈Finset.Ico (n+1) (N+1),Scales.Gamma q L j*groupedCost μ j t)):=hP
    _≤Cupper*(envelopeCoefficient*Scales.epsilon q L n*(1+t/Scales.tau q L n)^4):=
      mul_le_mul_of_nonneg_left
        (by simpa only [envelopeCoefficient,mul_assoc] using hEnvelope.1) hCupper.le
    _=(Cupper*envelopeCoefficient)*Scales.epsilon q L n*(1+t/Scales.tau q L n)^4:=by ring
    _≤phaseEnvelope Cupper*Scales.epsilon q L n*(1+t/Scales.tau q L n)^4:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPay
        (Scales.epsilon_pos (Scales.L_pos_of_log_eight_le hL) q n).le) (by positivity)
    _=Scales.epsilon q L n*phaseEnvelope Cupper*(1+t/Scales.tau q L n)^4:=by ring

theorem exists_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃Cupper>0,∃Cupperproj>0,
    ∃Cscaled>0,∃Cquad>0,∃Clinear≥1,∃Cres>0,∃Cphase>0,∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let Cevt:=eventConstant Cvar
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
      InitialComparisonData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPhaseCapability q L Bquiet δ Cphase N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedResidualCapability q L Bquiet δ Cphase Cres N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedRelativePhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT  ∧
      QuietOffsetGrowthData q L Cevt N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedScaledPhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      UpperData q L δ Cupper Cupperproj N (QuietHierarchyInitialCarrier.tag eQ pquiet)  :=by
  obtain ⟨Cupper,hCupper,Cupperproj,hCupperproj,hQuietUpper⟩:=exists_quiet_bound
  obtain ⟨Cscaled,hCscaled,Cquad,hCquad,Clinear,hClinear,Cres,hCres,Cphase,hCphase,sEnt,hEnt,
    ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,hChooser⟩:=HierarchyQuietSelectedScaledPhaseC1.exists_constants
      hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨Cupper,hCupper,Cupperproj,hCupperproj,
    Cscaled,hCscaled,Cquad,hCquad,Clinear,hClinear,Cres,hCres,Cphase,hCphase,sEnt,hEnt,
    ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,?_⟩
  intro Lrequest
  obtain ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hFamilies⟩:=hChooser Lrequest
  refine ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,?_⟩
  intro N
  obtain ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,
    hResidual,hRelative,hGrowth,hScaled⟩:=hFamilies N
  have hrn1:rn≤1:=by linarith only [hrnmax,hapmax]
  have hNew:=hQuietUpper hq hδ hδmax hrn hrn1 degrees hNumeric hQuiet
  exact ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,
    hResidual,hRelative,hGrowth,hScaled,hNew.1,hNew.2⟩

end EulerLean.Patch.HierarchyQuietSelectedNeutralUpperC1


/-! Public original-family callable. The two universal constants are fixed
before q,L,N and data; genuine QuietNumericalData and QuietData concern
THIS e,p. This is the existing proved envelope, with no new selector/lift. -/
namespace EulerLean.Patch.HierarchyQuietSelectedNeutralUpperC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedTriggeredInitializationC1 QuietHierarchyEulerParameterFamily
open HierarchyQuietSelectedScaledPhaseC1
open scoped ENNReal Topology

theorem from_original_quiet_data : ∃Cupper>0,∃Cproj>0,
    ∀ {q L B δ r C ε η : ℝ} {N : ℕ} {hq0 : 1 < q}, 3 ≤ q → 0 < δ → δ ≤ 1/64 → 0 < r → r ≤ 1 →
    ∀degrees:Finset ℕ,QuietNumericalData q L B ε δ r η (2*C) degrees→
    ∀{e:∀p:Parameters q L B N,LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
      {pquiet:Parameters q L B N},QuietData q L B δ r C N e pquiet→
    NeutralData q L N (QuietHierarchyInitialCarrier.tag e pquiet) ∧
      UpperData q L δ Cupper Cproj N (QuietHierarchyInitialCarrier.tag e pquiet):=by
  exact exists_quiet_bound

end EulerLean.Patch.HierarchyQuietSelectedNeutralUpperC1
