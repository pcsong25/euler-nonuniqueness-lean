import EulerLean.Patch.HierarchyQuietSelectedRelativePhaseC1
import EulerLean.Patch.HierarchySourceMidpointConfinementC1
import EulerLean.Patch.SourceNormalizedMidpointC1
import EulerLean.Vortex.SourceScaledQuadraticPhaseDifference

/-! Actual selected quiet offset growth and scaled quadratic phase error.
Original physical zero and both genuine selected phase witnesses are retained. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedScaledPhaseC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily CorrectedEnergyStatic
open ReceiverShootingPhaseInterval (mStar psiMinus psiPlus cw CW)
open ReceiverCoefficient SignedCoefficient
open HierarchyQuietSelectedGlobalPhaseC1 HierarchyQuietSelectedGlobalPhaseResidualC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchySourceCurrentWeightedDefectC1
open scoped ENNReal Topology

/-- Fixed after the SAME technical variance constant and before the scale. -/
def eventConstant (Cvar:ℝ):ℝ:=max 1 (256*(8+2*Cvar)*Real.exp 64)

private theorem clock_eq {q:ℝ} (hq:3≤q) (L:ℝ) (n:ℕ):
    Scales.tau q L n*Scales.d q L n*(Scales.h L^Scales.beta q*
      Scales.R L n^(Scales.nu q-3))=Scales.positionRatio q L n^3:=by
  rw [Scales.ExteriorClockCosts.hessian_instantaneous_clock_eq hq,
    Scales.positionRatio_eq_rpow hq,mul_pow,←Real.rpow_mul_natCast (Scales.R_pos L n).le]
  norm_num only [Nat.cast_ofNat]
  rw [show (2*Scales.alpha q)*(3:ℝ)=6*Scales.alpha q by ring]
  exact congrArg (fun z:ℝ=>z*Scales.R L n^(6*Scales.alpha q)) (Real.rpow_natCast (Scales.h L) 3)

private theorem fourth_clock_eq {q:ℝ} (hq:3≤q) (L:ℝ) (n:ℕ):
    Scales.positionRatio q L n^4/Scales.tau q L n=
      Scales.h L^(Scales.beta q+2)*Scales.R L n^(7*Scales.alpha q):=by
  rw [Scales.positionRatio_eq_exp hq,Scales.tau_eq_exp]
  simp only [Scales.h,div_eq_mul_inv,←Real.exp_neg]
  simp_rw [Scales.ExteriorHierarchySums.radius_power_eq_exp,←Real.exp_nat_mul,
    ←Real.exp_mul,←Real.exp_add]
  congr 1
  unfold Scales.beta
  ring

private theorem numerical_bounds {q L Cevt:ℝ} (hq:3≤q) (hL:0≤L) (hC:0<Cevt)
    (hExtra:Real.log Cevt/(Scales.beta q+2)≤L) (n:ℕ) (t:ℝ) (ht:t∈Icc (0:ℝ) 1):
    let p:=Scales.positionRatio q L n
    let B:=Cevt*p^2
    let A:=Cevt*(Scales.tau q L n*Scales.h L^Scales.beta q)
    0≤B ∧ B≤A ∧ p^2*B*(t/Scales.tau q L n)≤1:=by
  dsimp only
  have hτ:=Scales.tau_pos q L n
  have ha:=Scales.alpha_pos hq
  have hR1:Scales.R L n≤1:=by
    rw [Scales.R,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) (sq_nonneg _)
  have hBA:Cevt*Scales.positionRatio q L n^2≤
      Cevt*(Scales.tau q L n*Scales.h L^Scales.beta q):=by
    rw [Scales.ExteriorClockCosts.gradient_instantaneous_clock_eq,
      Scales.positionRatio_eq_rpow hq,mul_pow,←Real.rpow_mul_natCast (Scales.R_pos L n).le]
    norm_num only [Nat.cast_ofNat]
    rw [show (2*Scales.alpha q)*(2:ℝ)=4*Scales.alpha q by ring,
      ←Real.rpow_natCast (Scales.h L) 2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (Scales.R_pos L n) hR1 (by linarith only [ha]))
      (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) hC.le
  have hMajor:Cevt*Real.exp (-(Scales.beta q+2)*L)≤1:=by
    have hb:0<Scales.beta q+2:=by have :=Scales.beta_pos hq;linarith only [this]
    have hh:Real.log Cevt≤(Scales.beta q+2)*L:=by simpa only [mul_comm L] using (div_le_iff₀ hb).mp hExtra
    calc
      _=Real.exp (Real.log Cevt+(-(Scales.beta q+2)*L)):=by
        rw [Real.exp_add,Real.exp_log hC]
      _≤1:=Real.exp_le_one_iff.mpr (by linarith only [hh])
  refine ⟨mul_nonneg hC.le (sq_nonneg _),hBA,?_⟩
  calc
    Scales.positionRatio q L n^2*(Cevt*Scales.positionRatio q L n^2)*(t/Scales.tau q L n)=
        Cevt*t*(Scales.positionRatio q L n^4/Scales.tau q L n):=by ring
    _=Cevt*t*(Scales.h L^(Scales.beta q+2)*Scales.R L n^(7*Scales.alpha q)):=by rw [fourth_clock_eq hq]
    _≤Cevt*1*(Scales.h L^(Scales.beta q+2)*1):=mul_le_mul
      (mul_le_mul_of_nonneg_left ht.2 hC.le)
      (mul_le_mul_of_nonneg_left (Scales.ExteriorHierarchySums.radius_power_le_one hL
        (mul_nonneg (by norm_num) ha.le) n)
        (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
      (mul_nonneg (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
        (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le) (by positivity)
    _≤1:=by simpa only [mul_one,Scales.h,←Real.exp_mul,neg_mul,mul_comm L] using hMajor

/-- OUTPUT only: genuine first rows and the retained quiet time factor. -/
def QuietOffsetGrowthData (q L Cevt:ℝ) (N:ℕ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  ∀n:Fin (N+1),∀t∈Icc (0:ℝ) 1,
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let p:=Scales.positionRatio q L n
    let B:=Cevt*p^2
    let A:=Cevt*(τ*Scales.h L^Scales.beta q)
    (∀i,Integrable (fun x:Plane=>μ n i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ n i t) x • x) volume ∧
      center (density d 1 (μ n i t))=d⁻¹ • center (μ n i t)) ∧
    ‖offset q L n μ t‖≤p*B*(t/τ) ∧ 0≤B ∧ B≤A ∧ p^2*B*(t/τ)≤1

private theorem quiet_growth {q L B δ r C:ℝ} {N:ℕ} {hq0:1<q}
    (hq:3≤q) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:0<δ) (hδmax:δ≤1/64) (hC:1≤C)
    (hEta:∀n:ℕ,Scales.eta q L n≤1)
    (hExtra:Real.log (eventConstant (2*C))/(Scales.beta q+2)≤L)
    {e:∀p:Parameters q L B N,LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {pquiet:Parameters q L B N} (hQuiet:QuietData q L B δ r C N e pquiet):
    QuietOffsetGrowthData q L (eventConstant (2*C)) N (QuietHierarchyInitialCarrier.tag e pquiet):=by
  classical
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
      HierarchyVelocitySplitting.density q L N strength μ0:=Eventually.of_forall (fun x=>congrFun hInit x)
  have hRegular (k:Fin (N+1)):
      (∀t∈Icc (0:ℝ) 1,∀j,Integrable (fun x:Plane=>μ k j t x • x) volume ∧
        Integrable (fun x:Plane=>density (Scales.d q L k) 1 (μ k j t) x • x) volume ∧
        center (density (Scales.d q L k) 1 (μ k j t))=(Scales.d q L k)⁻¹ • center (μ k j t)) ∧
      (∀t∈Icc (0:ℝ) 1,∀R≥0,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
        (fun _ s=>Z s+(Scales.R L k:Plane)) t≤R ↔
        ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L k:Plane)) R→μ k j t x=0):=by
    have hk:((k:ℕ)≤N):=Nat.le_of_lt_succ k.isLt
    have hh:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L k)
      hflow hΩtr hΩ1 hΩTop (μ k) (μ0 k) (htr k)
      (fun j=>(hTags k hk j).1) (fun j=>(hTags k hk j).2.1)
      (fun j=>(hTags k hk j).2.2.1) (fun j=>(hTags k hk j).2.2.2.1)
      (fun j=>(hTags k hk j).2.2.2.2.1) (fun j=>(hTags k hk j).2.2.2.2.2) (Scales.R L k:Plane)
    dsimp only at hh
    exact ⟨hh.2.2.2.2.2.2.2.2.1,hh.2.2.2.2.2.1⟩
  have hMacro:∀t∈Icc (0:ℝ) 1,∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t x=0:=by
    intro t ht j hj i
    let k:Fin (N+1):=⟨j,Nat.lt_succ_of_le hj⟩
    exact (((hRegular k).2 t ht (δ*Scales.R L j)
      (mul_nonneg hδ.le (Scales.R_pos L j).le)).mp (hData t ht k).2.2.1.le) i
  dsimp only [QuietOffsetGrowthData]
  intro n t ht
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let H:=Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
  let Cvar:=2*C
  let M2:=256*H
  let F0:=2*M2*(2*d)^2+(M2/2)*(4*Cvar*(Scales.a q L n)^2)
  let Cchi:=256*(8+2*Cvar)*Real.exp 64
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hH:0<H:=mul_pos (Real.rpow_pos_of_pos (Scales.h_pos L) _) (Real.rpow_pos_of_pos (Scales.R_pos L n) _)
  have hnN:(n:ℕ)≤N:=Nat.le_of_lt_succ n.isLt
  have hCvar:0≤Cvar:=by dsimp only [Cvar];linarith only [hC]
  have hTopNow (v:ℝ) (hv:v∈Icc (0:ℝ) 1) (i:Fin 4):MemLp (μ n i v) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n i) (hTags n hnN i).2.1 v hv).1
  have hCenters (v:ℝ) (hv:v∈Icc (0:ℝ) 1) (i:Fin 4):centers (μ n) i v∈
      Metric.closedBall (Z v+(Scales.R L n:Plane)) (δ*Scales.R L n):=by
    have hp:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at v hv)
      (htr n i v hv) (memLp_one_iff_integrable.mp (hTags n hnN i).1) (hTags n hnN i).2.2.1
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n i) (hTags n hnN i).1 v hv).1
      (hTopNow v hv i) hp.2.1 (hp.2.2.trans (hTags n hnN i).2.2.2.1)
      (mul_nonneg hδ.le (Scales.R_pos L n).le) (hMacro v hv n hnN i)).2.2
  have hRadius (v:ℝ) (hv:v∈Icc (0:ℝ) 1):∀i,‖centers (μ n) i v-
      Vortex.centroid (centers (μ n) 0 v) (centers (μ n) 1 v) (centers (μ n) 2 v) (centers (μ n) 3 v)‖≤2*d:=by
    obtain ⟨p,hp,hξ,hChart⟩:=interior_subset (hData v hv n).1
    have hA:|p.1.1-1|≤1/16:=abs_le.mpr ⟨by linarith only [hp.1.1],by linarith only [hp.1.2]⟩
    have hU:|p.1.2.1|≤1/16:=abs_le.mpr ⟨by linarith only [hp.2.1.1],hp.2.1.2⟩
    have hV:|p.1.2.2|≤1/16:=abs_le.mpr ⟨by linarith only [hp.2.2.1],hp.2.2.2⟩
    exact (SourceChartPhysicalRadiusC1.bound_at hd (μ n · v) (hTopNow v hv)
      (fun _=>Z v+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n)
      (hMacro v hv n hnN) hA hU hV hξ hChart).2
  have hVar (v:ℝ) (hv:v∈Icc (0:ℝ) 1):(∑i,variance (μ n i v))≤4*Cvar*(Scales.a q L n)^2:=by
    simpa only [Cvar,show 4*(2*C)=8*C by ring] using (hData v hv n).2.2.2.le
  have hDisk (i:Fin 4):μ0 n i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      ((Scales.R L n:Plane)+d • CenteredGeometry.configuration 1 (pquiet.val n) 0 0 0 i):=by
    apply Eventually.of_forall
    intro x
    simp only [μ0,QuietHierarchyInitialCarrier.initialTag,dif_pos hnN,
      QuietHierarchyEulerParameterFamily.centers,TranslatedDiskLp.density,
      InitialClusterEnergy.translatedDensity,sub_eq_add_neg,d]
  have hZero:HierarchySourceMidpointDynamicsC1.midpoint (μ n) 0=0:=
    (HierarchySourceInitialMidpoint.source_zero zero_le_one q L n hflow (htr n)
      (Scales.R L n:Plane) 1 (pquiet.val n) 0 0 hDisk).2
  have hg:=HierarchySourceMidpointConfinementC1.bound zero_lt_one hq hL hScale hδ hδmax
    (show 0≤4*Cvar*(Scales.a q L n)^2 by positivity) hnN
    hflow hΩtr hΩ1 hΩTop μ μ0 (fun k _ i=>htr k i) hInitAE
    (fun k hk i=>(hTags k hk i).1) (fun k hk i=>(hTags k hk i).2.1)
    (fun k hk i=>(hTags k hk i).2.2.1) (fun k hk i=>(hTags k hk i).2.2.2.1)
    (fun i=>(hTags n hnN i).2.2.2.2.1) (fun i=>(hTags n hnN i).2.2.2.2.2)
    Z hMacro hCenters hRadius hVar t ht
  have ha:Scales.a q L n≤d:=by
    simpa only [Scales.a,mul_one] using mul_le_mul_of_nonneg_left (hEta n) hd.le
  have hF:F0≤(8+2*Cvar)*M2*d^2:=by
    have hh:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Scales.a_pos q L n).le ha 2)
      (show 0≤(M2/2)*(4*Cvar) by dsimp only [M2];positivity)
    dsimp only [F0]
    nlinarith only [hh]
  have hhb:Scales.h L^Scales.beta q≤1:=by
    rw [Scales.h,←Real.exp_mul,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Scales.L_pos_of_log_eight_le hL).le) (Scales.beta_pos hq).le
  have hExp:Real.exp ((64*Scales.h L^Scales.beta q)*t)≤Real.exp 64:=by
    apply Real.exp_le_exp.mpr
    calc
      _≤(64*1)*t:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhb (by norm_num)) ht.1
      _≤64:=by linarith only [ht.2]
  have hPhys:‖HierarchySourceMidpointDynamicsC1.midpoint (μ n) t‖≤Cchi*d^2*H*t:=by
    rw [hZero,norm_zero,zero_add] at hg
    change ‖HierarchySourceMidpointDynamicsC1.midpoint (μ n) t‖≤(F0*t)*Real.exp ((64*Scales.h L^Scales.beta q)*t) at hg
    calc
      _≤(F0*t)*Real.exp ((64*Scales.h L^Scales.beta q)*t):=hg
      _≤(((8+2*Cvar)*M2*d^2)*t)*Real.exp 64:=mul_le_mul
        (mul_le_mul_of_nonneg_right hF ht.1) hExp (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hCvar]:0≤8+2*Cvar)
          (by dsimp only [M2];exact mul_nonneg (by norm_num) hH.le)) (sq_nonneg d)) ht.1)
      _=Cchi*d^2*H*t:=by dsimp only [Cchi,M2];ring
  have hNorm:=SourceNormalizedMidpointC1.at_time (tin:=0) (τ:=1) (s:=t) hd hflow (htr n)
    (fun i=>(hTags n hnN i).2.1) (by simpa only [time,one_mul,zero_add] using ht)
    (fun _=>Z t+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n)
    (by simpa only [time,one_mul,zero_add] using hMacro t ht n hnN)
  have hOff:‖offset q L n μ t‖=‖HierarchySourceMidpointDynamicsC1.midpoint (μ n) t‖/d:=by
    simpa only [offset,axes,ClusterCorrectedTransport.centers,TransportMoment.centroid,
      SourceNormalizationExteriorC1.components,time,one_mul,zero_add] using hNorm.2.2.2.1
  have hBound:‖offset q L n μ t‖≤Scales.positionRatio q L n*
      (eventConstant Cvar*Scales.positionRatio q L n^2)*(t/τ):=by
    rw [hOff]
    apply (div_le_iff₀ hd).mpr
    have hCC:Cchi≤eventConstant Cvar:=le_max_right _ _
    have hh:=hPhys.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (sq_nonneg d)) hH.le) ht.1)
    apply hh.trans_eq
    have hClock:=clock_eq hq L n
    change τ*d*H=Scales.positionRatio q L n^3 at hClock
    calc
      _=(eventConstant Cvar*d*t/τ)*(τ*d*H):=by field_simp [hτ.ne']
      _=Scales.positionRatio q L n*(eventConstant Cvar*Scales.positionRatio q L n^2)*(t/τ)*d:=by
        rw [hClock];ring
  exact ⟨(hRegular n).1 t ht,hBound,numerical_bounds hq (Scales.L_pos_of_log_eight_le hL).le
    (zero_lt_one.trans_le (le_max_left _ _)) hExtra n t ht⟩


/-- OUTPUT only: the actual fine offset and scaled defect on the SAME lifts. -/
def ScaledQueryData (q L tin S Cscaled Cevt:ℝ) (n:ℕ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:Fin 2→ℝ→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  ∀s∈Icc (-(tin/τ)) S,
    let t:=time tin τ s
    let T:=tin/τ+s
    let pScale:=Scales.positionRatio q L n
    let B:=Cevt*pScale^2
    let A:=Cevt*(τ*Scales.h L^Scales.beta q)
    let γ:=fun h=>CenteredChart.axesCLM (fun i=>center (density d 1 (μ h n i t)))
    let p:Fin 2→FullChartSmooth.Parameters:=fun h=>
      ((Intrinsic.A (γ h).1.1 (γ h).1.2,ActualSaddle.U (γ h).1.1 (γ h).1.2,
        ActualSaddle.V (γ h).1.1 (γ h).1.2),(Φ h t,(γ h).2))
    let ξ:=pScale⁻¹ • ((γ 1).2-(γ 0).2)
    (γ 1).2-(γ 0).2=pScale • ξ ∧
    ‖(γ 0).2‖≤pScale*B*T ∧ 0≤T ∧ 0≤B ∧ B≤A ∧ pScale^2*B*T≤1 ∧
    |SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0)|≤
      Cscaled*(pScale^2*(B*T*‖ξ‖+‖ξ‖^2)+A*T*
        ‖SourceQuadraticOffsetDifference.shapeCoordinates (p 1)-
          SourceQuadraticOffsetDifference.shapeCoordinates (p 0)‖)

/-- OUTPUT only: ENTIRE old relative packet and its SAME pair of lifts. -/
def ScaledRelativePhaseData (q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt : ℝ) (n N : ℕ)
    (Ω : Fin 2→ℝ→Plane→ℝ) (μ : Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) : Prop :=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let s0:=tin/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components tin τ d (μ h n)
  let un:=fun h=>velocity tin τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h s j=>centers (ν h) j s
  let γ:=fun h s=>CenteredChart.axesCLM (y h s)
  ∃Φ:Fin 2→ℝ→ℝ,(∀h,PhaseWitnessData q L δ tin S Cphase Cres n N (Ω h) (μ h) (Φ h)) ∧ (
    let Θ:=fun h s=>Φ h (time tin τ s)
    let ΔΘ:=fun s=>Θ 1 s-Θ 0 s
    AbsolutelyContinuousOnInterval ΔΘ (-s0) S ∧ ContinuousOn ΔΘ (Icc (-s0) S) ∧
    ContDiffOn ℝ 1 ΔΘ (Ioo (-s0) S) ∧ ΔΘ (-s0)=0 ∧
    ∀s∈Ioo (-s0) S,∀Z:Fin 2→Plane,∀r ell:ℝ,
      0 < r → 0 < ell → r ≤ ell/8 → 4*(d*r) < δ*Scales.R L n →
      (∀h,∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (Z h+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ h k j (time tin τ s) x=0)→
      (∀h j,centers (μ h n) j (time tin τ s)∈Metric.closedBall
        (Z h+(Scales.R L n:Plane)) (δ*Scales.R L n))→
      (∀h j,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers (ν h) j s) r→ν h j s x=0)→
      (∀h i j,j≠i→ell≤‖centers (ν h) i s-centers (ν h) j s‖)→
      let p:Fin 2→FullChartSmooth.Parameters:=fun h=>
        ((Intrinsic.A (γ h s).1.1 (γ h s).1.2,ActualSaddle.U (γ h s).1.1 (γ h s).1.2,
          ActualSaddle.V (γ h s).1.1 (γ h s).1.2),(Θ h s,(γ h s).2))
      let m:=fun h=>Vortex.centroid (y h s 0) (y h s 1) (y h s 2) (y h s 3)
      let Fℓ:=fun h=>HierarchyNormalizedRemoteSplit.centered tin τ d
        (HierarchyNormalizedRemoteSplit.lower q L n strength (μ h)) s (m h)
      let Fᵤ:=fun h=>HierarchyNormalizedRemoteSplit.centered tin τ d
        (HierarchyNormalizedRemoteSplit.upper q L N n strength (μ h)) s (m h)
      let Pℓ:=fun h=>SourcePhaseProjection.projected (p h) (Fℓ h)
      let Pᵤ:=fun h=>SourcePhaseProjection.projected (p h) (Fᵤ h)
      let e:=fun h j=>deriv (centroid (ν h j)) s-
        PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) s j
      let E:=fun h=>(1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r)
        (centers (ν h)) (Vn h) s)*(∑j,CorrectedEnergyStatic.variance (ν h j s))
      let ρ:=(SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0))+
        (Pℓ 1-Pℓ 0)+(Pᵤ 1-Pᵤ 0)+
        (HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0))
      let R:=SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*((p 1).1.1-(p 0).1.1)+
        SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*((p 1).1.2.1-(p 0).1.2.1)+
        SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*((p 1).1.2.2-(p 0).1.2.2)+ρ
      (∀h,SourcePhaseProjection.projected (p h) (fun x=>Vn h s (m h+x))=Pℓ h+Pᵤ h) ∧
      |SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1|≤Clinear ∧
      |SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1|≤Clinear ∧
      |SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1|≤Clinear ∧
      HasDerivAt ΔΘ R s ∧ deriv ΔΘ s=R ∧
      |ρ|≤Cquad*((‖(p 1).2.2‖+‖(p 0).2.2‖)*‖(p 1).2.2-(p 0).2.2‖+
        ‖(p 0).2.2‖^2*‖SourceQuadraticOffsetDifference.shapeCoordinates (p 1)-
          SourceQuadraticOffsetDifference.shapeCoordinates (p 0)‖)+
        |Pℓ 1-Pℓ 0|+|Pᵤ 1-Pᵤ 0|+Cres*(E 1+E 0)) ∧
    ScaledQueryData q L tin S Cscaled Cevt n μ Φ

private theorem forget_pair {α:Type*} {P Q R:α→Prop}
    (h:∃x,P x ∧ Q x ∧ R x):∃x,P x ∧ Q x:=
  h.imp (fun _ hx=>⟨hx.1,hx.2.1⟩)

private theorem attach_pair {α:Type*} {P Q R:α→Prop}
    (h:∃x,P x ∧ Q x) (hR:∀x,R x):∃x,P x ∧ Q x ∧ R x:=
  h.imp (fun x hx=>⟨hx.1,hx.2,hR x⟩)

private theorem forget_scaled {q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt:ℝ}
    {n N:ℕ} {Ω:Fin 2→ℝ→Plane→ℝ} {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ}
    (h:ScaledRelativePhaseData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt n N Ω μ):
    RelativePhaseData q L δ tin S Cphase Cres Cquad Clinear n N Ω μ:=by
  exact forget_pair h

private theorem append_scaled {q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt:ℝ}
    {n N:ℕ} {Ω:Fin 2→ℝ→Plane→ℝ} {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ}
    (_hq:3≤q) (hn:(n:ℕ)≤N) (_htin:0≤tin) (_hS:0≤S) (hEnd:tin+Scales.tau q L n*S≤1)
    (hQuiet:QuietOffsetGrowthData q L Cevt N (μ 0))
    (hBox:∀h,∀t∈Icc (0:ℝ) (tin+Scales.tau q L n*S),axes q L n (μ h) t∈SourceQuietChartClosure.sourceBox)
    (hStatic:∀(p₁ p₀:FullChartSmooth.Parameters)(pScale B T A E:ℝ)(ξ:Plane),
      p₁.1∈smallSaddleBox→p₀.1∈smallSaddleBox→‖p₁.2.2‖≤1/16→‖p₀.2.2‖≤1/16→
      0≤pScale→0≤B→0≤T→B≤A→p₁.2.2-p₀.2.2=pScale • ξ→
      ‖p₀.2.2‖≤pScale*B*T→pScale^2*B*T≤1→
      ‖SourceQuadraticOffsetDifference.shapeCoordinates p₁-SourceQuadraticOffsetDifference.shapeCoordinates p₀‖≤E→
      |SourceQuadraticPhaseDifference.phaseError p₁-SourceQuadraticPhaseDifference.phaseError p₀|≤
        Cscaled*(pScale^2*(B*T*‖ξ‖+‖ξ‖^2)+A*T*E))
    (hGiven:RelativePhaseData q L δ tin S Cphase Cres Cquad Clinear n N Ω μ):
    ScaledRelativePhaseData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt n N Ω μ:=by
  apply attach_pair hGiven
  intro Φ
  dsimp only [ScaledQueryData]
  intro s hs
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let t:=time tin τ s
  let T:=tin/τ+s
  let pScale:=Scales.positionRatio q L n
  let γ:=fun h=>axes q L n (μ h) t
  let p:Fin 2→FullChartSmooth.Parameters:=fun h=>
    ((Intrinsic.A (γ h).1.1 (γ h).1.2,ActualSaddle.U (γ h).1.1 (γ h).1.2,
      ActualSaddle.V (γ h).1.1 (γ h).1.2),(Φ h t,(γ h).2))
  let ξ:=pScale⁻¹ • ((γ 1).2-(γ 0).2)
  have hτ:0<τ:=Scales.tau_pos q L n
  have hT:T=t/τ:=by dsimp only [T,t,time];field_simp [hτ.ne']
  have ht:t∈Icc (0:ℝ) (tin+τ*S):=by
    constructor
    · have hh:=mul_nonneg hτ.le (by linarith only [hs.1]:0≤s+tin/τ)
      have he:τ*(s+tin/τ)=t:=by dsimp only [t,time];field_simp [hτ.ne'];ring
      rwa [he] at hh
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hEnd⟩
  have hQ:=hQuiet ⟨n,Nat.lt_succ_of_le hn⟩ t ht1
  have hSmall (h:Fin 2):(p h).1∈smallSaddleBox ∧ ‖(p h).2.2‖≤1/16:=by
    have hb:=hBox h t ht
    obtain ⟨hUEq,hVEq,hA,hU,hV,hξ,_⟩:=SourceQuietChartPaths.coordinates hb
    rw [hUEq] at hU
    rw [hVEq] at hV
    refine ⟨?_,hξ⟩
    change (Intrinsic.A (γ h).1.1 (γ h).1.2,ActualSaddle.U (γ h).1.1 (γ h).1.2,
      ActualSaddle.V (γ h).1.1 (γ h).1.2)∈smallSaddleBox
    refine ⟨?_,?_,?_⟩ <;> constructor <;>
      linarith only [(abs_le.mp hA).1,(abs_le.mp hA).2,(abs_le.mp hU).1,
        (abs_le.mp hU).2,(abs_le.mp hV).1,(abs_le.mp hV).2]
  have hDelta:(γ 1).2-(γ 0).2=pScale • ξ:=by
    dsimp only [ξ]
    rw [smul_smul,mul_inv_cancel₀ (Scales.positionRatio_pos q L n).ne',one_smul]
  have hT0:0≤T:=by rw [hT];exact div_nonneg ht.1 hτ.le
  have hQuietBound:‖(γ 0).2‖≤pScale*(Cevt*pScale^2)*T:=by
    rw [hT]
    exact hQ.2.1
  have hSmallCoeff:pScale^2*(Cevt*pScale^2)*T≤1:=by rw [hT];exact hQ.2.2.2.2
  refine ⟨hDelta,hQuietBound,hT0,hQ.2.2.1,hQ.2.2.2.1,hSmallCoeff,?_⟩
  exact hStatic (p 1) (p 0) pScale (Cevt*pScale^2) T
    (Cevt*(τ*Scales.h L^Scales.beta q))
    ‖SourceQuadraticOffsetDifference.shapeCoordinates (p 1)-SourceQuadraticOffsetDifference.shapeCoordinates (p 0)‖ ξ
    (hSmall 1).1 (hSmall 0).1 (hSmall 1).2 (hSmall 0).2
    (Scales.positionRatio_pos q L n).le hQ.2.2.1 hT0 hQ.2.2.2.1
    hDelta hQuietBound hSmallCoeff le_rfl

/-- OUTPUT only: SAME original selected families, without new ordinary guards. -/
def SelectedScaledPhaseCapability (q L B δ Cphase Cres Cquad Clinear Cscaled Cevt:ℝ) (N:ℕ) (p:Parameters q L B N) (u:ℝ→VortexState)
    {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀tin S:ℝ,0≤tin→0≤S→
    0<tin+Scales.tau q L n*S→tin+Scales.tau q L n*S≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    (∀t∈Icc (0:ℝ) (tin+Scales.tau q L n*S),CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L n) 1 (μ 1 n i t)))∈SourceQuietChartClosure.sourceBox)→
    ScaledRelativePhaseData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt n N Ω μ

theorem exists_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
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
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT :=by
  obtain ⟨Cscaled,hCscaled,hScaled⟩:=SourceScaledQuadraticPhaseDifference.exists_bound
  obtain ⟨Cquad,hCquad,Clinear,hClinear,Cres,hCres,Cphase,hCphase,sEnt,hEnt,
    ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,hChooser⟩:=HierarchyQuietSelectedRelativePhaseC1.exists_constants
      hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨Cscaled,hCscaled,Cquad,hCquad,Clinear,hClinear,Cres,hCres,Cphase,hCphase,sEnt,hEnt,
    ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,?_⟩
  intro Lrequest
  let Le:=Real.log (eventConstant (2*Cquiet))/(Scales.beta q+2)
  obtain ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hFamilies⟩:=hChooser (max Lrequest Le)
  have hExtra:Le≤L:=(le_max_right Lrequest Le).trans ((le_max_right Ltop _).trans hL)
  refine ⟨L,(max_le_max_left Ltop (le_max_left Lrequest Le)).trans hL,
    hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,?_⟩
  intro N
  let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant (2*Cquiet)
  obtain ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,hResidual,hRelative⟩:=hFamilies N
  have hQuietGrowth:=quiet_growth hq hNumeric.1 hNumeric.2.1 hδ hδmax hCquiet
    (fun n=>(hNumeric.2.2.1 n).2.2.le) hExtra hQuiet
  have hNew:SelectedScaledPhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled
      (eventConstant (2*Cquiet)) N pquiet u eQ eT:=by
    dsimp only [SelectedScaledPhaseCapability]
    intro ψ n hn tin S htin hS hPos hEnd hBoxT
    apply append_scaled hq (Nat.le_of_lt_succ n.isLt) htin hS hEnd hQuietGrowth
    · intro h t ht
      fin_cases h
      · exact interior_subset ((hQuiet.2.2.2.2.2.2.2.2.2.2) t ⟨ht.1,ht.2.trans hEnd⟩ n).1
      · exact hBoxT t ht
    · exact hScaled
    · exact hRelative ψ n hn tin S htin hS hPos hEnd hBoxT
  refine ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,hResidual,?_,hQuietGrowth,hNew⟩
  dsimp only [SelectedRelativePhaseCapability]
  intro ψ n hn tin S htin hS hPos hEnd hBoxT
  exact forget_scaled (hNew ψ n hn tin S htin hS hPos hEnd hBoxT)

end EulerLean.Patch.HierarchyQuietSelectedScaledPhaseC1
