import EulerLean.Patch.OriginalFamilyQuietPatch
import EulerLean.Scales.SourceEtaSmall

/-! Same-original quiet full-age offset and scaled quadratic phase.
Actual transport, midpoint initial zero and original physical elapsed time
precede all normalization. Existing generic ScaledPhaseC1 proofs are reused,
without selecting a new family or real phase. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalFamilyScaledOffsetHelper
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedAngularPatchC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchySourceCurrentWeightedDefectC1 QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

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


private theorem scaled_query {q L tin S Cscaled Cevt:ℝ}
    {n N:ℕ} {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ}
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
    (Φ:Fin 2→ℝ→ℝ):ScaledQueryData q L tin S Cscaled Cevt n μ Φ:=by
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

theorem exists_constants : ∃Cres>0,∃Cphase>0,∃Cscaled>0,
    ∀{q L B δ rn CQ:ℝ} {N:ℕ} {hq₁:1<q},
    3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→0<δ→δ≤1/64→ 0 < rn → rn ≤ 1/16 →
    (∀m:ℕ,4*(Scales.d q L m*rn)<δ*Scales.R L m)→
    (∀m:ℕ,B*Scales.ReferenceBox.width q L m<1/16)→
    1≤CQ→Real.log (eventConstant (2*CQ))/(Scales.beta q+2)≤L→
    ∀(p:Parameters q L B N) (u:ℝ→VortexState)
      (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p→
    TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT→
    LowerMatchingData q L B N p u eQ eT→
    ∀ψ:ℝ,∀n:ℕ,n<N→∀T:ℝ,0<T→T≤1→
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    (∀t∈Icc (0:ℝ) T,∀j≤n,CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L j) 1 (μ 1 j i t)))∈SourceQuietChartClosure.sourceBox)→
    ∃Φ:Fin (n+1)→Fin 2→ℝ→ℝ,
      (((∀j:Fin (n+1),∀h:Fin 2,PhaseWitnessData q L δ 0 (T/Scales.tau q L j) Cphase Cres j N (Ω h) (μ h) (Φ j h)) ∧
      (∀j:Fin (n+1),ActualReceiverCenteredPaths.ChartRows q L T j μ (Φ j)) ∧
      ClosedParameterData q L T n μ Φ ∧ ActualParameterJetsData q L T n N Ω μ Φ ∧
      ∀j:Fin (n+1),∀φ:ℝ→ℝ,
        OriginalReceiverStoppedCharts.QuietLift q L j (μ 0) φ→EqOn φ (Φ j 0) (Icc (0:ℝ) T)) ∧
      QuietPatchBudgetData q L δ rn (2*CQ) N (Ω 0) (μ 0) ∧
      ∀j:Fin (n+1),QuietAngularPatchData q L rn 0 (T/Scales.tau q L j)
        (patchConstant (2*CQ) Cres) j (Ω 0) (μ 0) (Φ j 0)) ∧
      QuietOffsetGrowthData q L (eventConstant (2*CQ)) N (μ 0) ∧
      ∀j:Fin (n+1),∀tin S:ℝ,0≤tin→0≤S→tin+Scales.tau q L j*S≤T→
        ScaledQueryData q L tin S Cscaled (eventConstant (2*CQ)) j μ (Φ j)  :=by
  obtain ⟨Cres,hCres,Cphase,hCphase,hFamilies⟩:=OriginalFamilyQuietPatchHelper.exists_constants
  obtain ⟨Cscaled,hCscaled,hStatic⟩:=SourceScaledQuadraticPhaseDifference.exists_bound
  refine ⟨Cres,hCres,Cphase,hCphase,Cscaled,hCscaled,?_⟩
  intro q L B δ rn CQ N hq₁ hq hL hScale hδ hδmax hrn hrnmax hMargin hWidth hCQ hExtra
    p u eQ eT hQuiet hTagT hLower ψ n hn T hT hT1
  dsimp only
  intro hBoxT
  obtain ⟨Φ,hOld⟩:=hFamilies hq hL hScale hδ hδmax hrn hrnmax hMargin hWidth
    p u eQ eT hQuiet hTagT hLower ψ n hn T hT hT1 hBoxT
  have hEta (j:ℕ):Scales.eta q L j≤1:=
    (Scales.SourceEtaSmall.eta_le_etaStar hq (Scales.L_pos_of_log_eight_le hL).le j).trans
      (Scales.etaStar_le_one hq (Scales.L_pos_of_log_eight_le hL).le)
  have hGrowth:=quiet_growth hq hL hScale hδ hδmax hCQ hEta hExtra hQuiet
  refine ⟨Φ,hOld,hGrowth,?_⟩
  intro j tin S htin hS hEnd
  apply scaled_query hq ((Nat.le_of_lt_succ j.isLt).trans hn.le) htin hS
    (hEnd.trans hT1) hGrowth ?_ hStatic (Φ j)
  intro h t ht
  have hRows:=hOld.1.2.1 j t ⟨ht.1,ht.2.trans hEnd⟩ h
  exact ⟨_,hRows.2.1,hRows.2.2.1,hRows.2.2.2⟩

end EulerLean.Patch.OriginalFamilyScaledOffsetHelper
