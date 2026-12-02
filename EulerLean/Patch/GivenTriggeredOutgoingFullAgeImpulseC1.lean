import EulerLean.Patch.TriggeredFixedArcEntryImpulseC1
import EulerLean.Patch.HierarchyOutgoingPairImpulseGrowthC1

/-!
# PRIVATE actual outgoing continuation at full original physical age

Printed43--44: the SAME actual rate packet and true original physical-zero
FTC give stage growth retaining I(te). The already-proved triggered arc
entry packet then pays this value. This is an internal given-packet
consumer, not a closed selected/uniform geometry factory or Main theorem.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredOutgoingFullAgeImpulseHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open HierarchyOutgoingPairImpulseRateC1 HierarchyOutgoingPairImpulseGrowthC1
open TriggeredFixedArcEntryImpulseHelper
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- ENTIRE actual original impulse dynamics, OUTPUT only and derived internally. -/
def OriginalImpulseDynamicsData (T q L:ℝ) (N nPrev:ℕ)
    (Ω:ℝ→Plane→ℝ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
    let Γ:=Scales.Gamma q L (nPrev+1)
    let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ (nPrev+1))
    let u:=fun t=>canonicalVelocity (Ω t)
    let F:=fun t=>HierarchyExteriorFiniteGradient.field q L N (nPrev+1) strength (fun j i=>μ j i t)
    let I:=centroid ω
    let R:=centroidRate ω F
    (∀t∈Icc (0:ℝ) T,(fun x=>u t x-canonicalVelocity (ω t) x)=F t) ∧
    AbsolutelyContinuousOnInterval I 0 T ∧ ContDiffOn ℝ 1 I (Ioo 0 T) ∧
      ContinuousOn R (Icc 0 T) ∧ Integrable R ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
      (∀t∈Icc (0:ℝ) T,
        (∀i,Integrable (fun x:Plane=>μ (nPrev+1) i t x • x) volume ∧
          Integrable (fun x:Plane=>μ (nPrev+1) i t x • u t x) volume ∧
          Integrable (fun x:Plane=>μ (nPrev+1) i t x • canonicalVelocity (ω t) x) volume ∧
          Integrable (fun x:Plane=>μ (nPrev+1) i t x • F t x) volume) ∧
        Integrable (fun x:Plane=>ω t x • x) volume ∧
        Integrable (fun x:Plane=>ω t x • u t x) volume ∧
        Integrable (fun x:Plane=>ω t x • canonicalVelocity (ω t) x) volume ∧
        Integrable (fun x:Plane=>ω t x • F t x) volume ∧
        I t=(∑i:Fin 4,(Γ*strength i) • CorrectedEnergyStatic.center (μ (nPrev+1) i t)) ∧
        (∫x:Plane,ω t x • canonicalVelocity (ω t) x)=0 ∧ centroidRate ω u t=R t) ∧
      (∀t∈Ioo (0:ℝ) T,HasDerivAt I (R t) t) ∧
      ∀t∈Icc (0:ℝ) T,I t=I 0+∫s in 0..t,R s

private theorem stage_from_same_rate {T q L tin K S:ℝ} {nPrev N:ℕ}
    (hT:0<T) (hK:16≤K) (htin:0≤tin) (hS:0<S)
    (hEnd:tin+Scales.tau q L (nPrev+1)*S≤T) (hnN:nPrev+1≤N)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀j≤N,∀i,Flow.ExactTransportOn T (μ j i) (μ₀ j i) X)
    (hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1:∀j≤N,∀i,MemLp (μ₀ j i) 1 volume)
    (hTop:∀j≤N,∀i,MemLp (μ₀ j i) ⊤ volume)
    (hCS:∀j≤N,∀i,HasCompactSupport (μ₀ j i))
    (hμ:∀j≤N,∀i,AEStronglyMeasurable (Function.uncurry (μ j i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hRateData:∀σ∈Icc (0:ℝ) S,time tin (Scales.tau q L (nPrev+1)) σ∈Ioo (0:ℝ) T→
      ImpulseRateData q L N nPrev μ tin K σ):
    OriginalImpulseDynamicsData T q L N nPrev Ω μ ∧
      ∀σ∈Icc (0:ℝ) S,StageGrowthData q L nPrev μ tin K σ:=by
  let d:=Scales.d q L (nPrev+1)
  let τ:=Scales.tau q L (nPrev+1)
  let Γ:=Scales.Gamma q L (nPrev+1)
  let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ (nPrev+1))
  let F:=fun t=>HierarchyExteriorFiniteGradient.field q L N (nPrev+1) strength (fun j i=>μ j i t)
  let I:=TransportMoment.centroid ω
  let R:=centroidRate ω F
  let H:=256*Scales.h L^Scales.beta q*Scales.R L nPrev^(Scales.nu q-3)
  let M:=64*Scales.h L^Scales.beta q
  let A:=14*K+12
  let U:=τ*S
  let D:=fun v:ℝ=>‖I (tin+v)‖
  let Rshift:=fun v:ℝ=>R (tin+v)
  let f:=fun v:ℝ=>H*Γ*(A*d^2+14*Γ*v)
  have hτ:0<τ:=Scales.tau_pos q L (nPrev+1)
  have hΓ:0<Γ:=Scales.Gamma_pos q L (nPrev+1)
  have hU:0<U:=mul_pos hτ hS
  have hM:0≤M:=mul_nonneg (by norm_num : (0:ℝ)≤64)
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hH:0≤H:=mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤256)
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
    (Real.rpow_pos_of_pos (Scales.R_pos L nPrev) _).le
  have hA:0≤A:=by dsimp only [A]; linarith only [hK]
  have hTime (v:ℝ) (hv:v∈Icc (0:ℝ) U):tin+v∈Icc (0:ℝ) T:=
    ⟨add_nonneg htin hv.1,(add_le_add le_rfl hv.2).trans hEnd⟩
  have hTimeOpen (v:ℝ) (hv:v∈Ioo (0:ℝ) U):tin+v∈Ioo (0:ℝ) T:=
    ⟨add_pos_of_nonneg_of_pos htin hv.1,(add_lt_add_of_le_of_lt (le_refl tin) hv.2).trans_le hEnd⟩
  have hTin:tin∈Icc (0:ℝ) T:=by simpa only [add_zero] using hTime 0 ⟨le_rfl,hU.le⟩
  have hDynamics:=HierarchySignedImpulseDynamicsC1.at_index hT hnN hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop (hCS (nPrev+1) hnN) (hμ (nPrev+1) hnN)
  refine ⟨hDynamics,?_⟩
  obtain ⟨hField,hAC,hC1,hRC,hRI,hCurrent,hJet,hFTC⟩:=hDynamics
  change (∀t∈Ioo (0:ℝ) T,HasDerivAt I (R t) t) at hJet
  change (∀t∈Icc (0:ℝ) T,I t=I 0+∫v in 0..t,R v) at hFTC
  have hIC:ContinuousOn I (Icc (0:ℝ) T):=hAC.continuousOn.mono Icc_subset_uIcc
  have hShift:ContinuousOn (fun v:ℝ=>tin+v) (Icc (0:ℝ) U):=by fun_prop
  have hDC:ContinuousOn D (Icc (0:ℝ) U):=(hIC.comp hShift hTime).norm
  have hRSC:ContinuousOn Rshift (Icc (0:ℝ) U):=hRC.comp hShift hTime
  have hDI:IntervalIntegrable D volume 0 U:=hDC.intervalIntegrable_of_Icc hU.le
  have hRSI:IntervalIntegrable Rshift volume 0 U:=hRSC.intervalIntegrable_of_Icc hU.le
  have hfC:Continuous f:=by dsimp only [f]; fun_prop
  have hfI:IntervalIntegrable f volume 0 U:=hfC.intervalIntegrable 0 U
  have hMajorI:IntervalIntegrable (fun v=>M*D v+f v) volume 0 U:=
    (hDI.const_mul M).add hfI
  have hf0:∀ᵐv∂((volume:Measure ℝ).restrict (Icc 0 U)),0≤f v:=by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact mul_nonneg (mul_nonneg hH hΓ.le)
      (add_nonneg (mul_nonneg hA (sq_nonneg d)) (mul_nonneg (by positivity : 0≤14*Γ) hv.1))
  have hRate (v:ℝ) (hv:v∈Ioo (0:ℝ) U):‖Rshift v‖≤M*D v+f v:=by
    have hNative:v/τ∈Icc (0:ℝ) S:=⟨div_nonneg hv.1.le hτ.le,
      (div_le_iff₀ hτ).mpr (by simpa only [U,mul_comm] using hv.2.le)⟩
    have hTimeEq:time tin τ (v/τ)=tin+v:=by dsimp only [time]; field_simp
    have hPhys:time tin τ (v/τ)∈Ioo (0:ℝ) T:=hTimeEq.symm ▸ hTimeOpen v hv
    have hData:=hRateData (v/τ) hNative hPhys
    dsimp only [HierarchyOutgoingPairImpulseRateC1.ImpulseRateData] at hData
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hh⟩:=hData
    change ‖deriv I (time tin τ (v/τ))‖≤M*‖I (time tin τ (v/τ))‖+
      H*Γ*(A*d^2+14*Γ*(time tin τ (v/τ)-tin)) at hh
    rw [hTimeEq,add_sub_cancel_left] at hh
    change ‖deriv I (tin+v)‖≤M*D v+f v at hh
    rw [(hJet (tin+v) (hTimeOpen v hv)).deriv] at hh
    exact hh
  have hRateAE:∀ᵐv∂((volume:Measure ℝ).restrict (Ioo 0 U)),‖Rshift v‖≤M*D v+f v:=
    (ae_restrict_mem measurableSet_Ioo).mono (fun v hv=>hRate v hv)
  have hRateClosed:∀ᵐv∂((volume:Measure ℝ).restrict (Icc 0 U)),‖Rshift v‖≤M*D v+f v:=by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hRateAE
  have hRIT:IntervalIntegrable R volume 0 T:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hRI
  have hR0tin:IntervalIntegrable R volume 0 tin:=hRIT.mono_set (by
    simpa only [uIcc_of_le hTin.1,uIcc_of_le hT.le] using Icc_subset_Icc le_rfl hTin.2)
  have hStageFTC (v:ℝ) (hv:v∈Icc (0:ℝ) U):I (tin+v)=I tin+∫w in 0..v,Rshift w:=by
    have hR0time:IntervalIntegrable R volume 0 (tin+v):=hRIT.mono_set (by
      simpa only [uIcc_of_le (hTime v hv).1,uIcc_of_le hT.le] using
        Icc_subset_Icc le_rfl (hTime v hv).2)
    have hSub:I (tin+v)-I tin=∫w in tin..tin+v,R w:=by
      rw [hFTC (tin+v) (hTime v hv),hFTC tin hTin]
      simpa only [add_sub_add_left_eq_sub] using
        intervalIntegral.integral_interval_sub_left hR0time hR0tin
    have hTranslation:(∫w in 0..v,Rshift w)=∫w in tin..tin+v,R w:=by
      simpa only [Rshift,add_zero] using
        intervalIntegral.integral_comp_add_left (f:=R) (a:=0) (b:=v) tin
    rw [←hTranslation] at hSub
    exact (sub_eq_iff_eq_add.mp hSub).trans (add_comm _ _)
  have hIntegral (v:ℝ) (hv:v∈Icc (0:ℝ) U):D v≤D 0+∫w in 0..v,M*D w+f w:=by
    have hSub:uIcc (0:ℝ) v⊆uIcc 0 U:=by
      simpa only [uIcc_of_le hv.1,uIcc_of_le hU.le] using Icc_subset_Icc le_rfl hv.2
    have hNormI:IntervalIntegrable (fun w=>‖Rshift w‖) volume 0 v:=(hRSI.mono_set hSub).norm
    have hDomI:IntervalIntegrable (fun w=>M*D w+f w) volume 0 v:=hMajorI.mono_set hSub
    have hCompare:=intervalIntegral.integral_mono_ae_restrict hv.1 hNormI hDomI
      (hRateClosed.filter_mono (ae_mono
        (Measure.restrict_mono (Icc_subset_Icc le_rfl hv.2) le_rfl)))
    calc
      D v=‖I tin+∫w in 0..v,Rshift w‖:=congrArg norm (hStageFTC v hv)
      _≤‖I tin‖+‖∫w in 0..v,Rshift w‖:=norm_add_le _ _
      _≤‖I tin‖+∫w in 0..v,‖Rshift w‖:=add_le_add le_rfl
        (intervalIntegral.norm_integral_le_integral_norm hv.1)
      _≤D 0+∫w in 0..v,M*D w+f w:=by simpa only [D,add_zero] using add_le_add le_rfl hCompare
  have hStageGrowth:=ContinuousIntegratedGronwall.bound hU.le hM hDC hfI hf0 hIntegral
  have hForceIntegral (v:ℝ):(∫w in 0..v,f w)=H*Γ*(A*d^2*v+7*Γ*v^2):=by
    have hConstI:IntervalIntegrable (fun _:ℝ=>A*d^2) volume 0 v:=intervalIntegrable_const
    have hLinI:IntervalIntegrable (fun w:ℝ=>14*Γ*w) volume 0 v:=
      (continuous_id.intervalIntegrable 0 v).const_mul (14*Γ)
    dsimp only [f]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hConstI hLinI,
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
    ring
  intro σ hσ
  have hElapsed:τ*σ∈Icc (0:ℝ) U:=⟨mul_nonneg hτ.le hσ.1,mul_le_mul_of_nonneg_left hσ.2 hτ.le⟩
  have hh:=hStageGrowth (τ*σ) hElapsed
  rw [hForceIntegral] at hh
  simpa only [D,add_zero,StageGrowthData,time] using hh


private theorem full_age_scalar {X Z M te u E A C:ℝ} (hX:0≤X) (hZ:0≤Z)
    (hM:0≤M) (hte:0≤te) (hu:0≤u) (hA:0≤A) (hE:E≤C) (hAC:A≤C) (h7:7≤C):
    (E*X*te*Real.exp (M*te)+(A*X*u+7*Z*u^2))*Real.exp (M*u)≤
      C*(X*(te+u)+Z*(te+u)^2)*Real.exp (M*(te+u)):=by
  have hC:0≤C:=by linarith
  have he:1≤Real.exp (M*te):=Real.one_le_exp (mul_nonneg hM hte)
  have hLinear:E*X*te+A*X*u≤C*(X*(te+u)):=by
    have h1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE hX) hte
    have h2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hX) hu
    nlinarith only [h1,h2]
  have hQuad:7*Z*u^2≤C*Z*(te+u)^2:=by
    calc
      _≤C*Z*u^2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h7 hZ) (sq_nonneg u)
      _≤_:=mul_le_mul_of_nonneg_left (show u^2≤(te+u)^2 by nlinarith [mul_nonneg hte hu])
        (mul_nonneg hC hZ)
  have hSum:E*X*te+(A*X*u+7*Z*u^2)≤C*(X*(te+u)+Z*(te+u)^2):=by
    nlinarith only [hLinear,hQuad]
  have hForce:0≤A*X*u+7*Z*u^2:=by positivity
  calc
    _≤((E*X*te+(A*X*u+7*Z*u^2))*Real.exp (M*te))*Real.exp (M*u):=by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      nlinarith only [mul_nonneg hForce (sub_nonneg.mpr he)]
    _≤(C*(X*(te+u)+Z*(te+u)^2)*Real.exp (M*te))*Real.exp (M*u):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSum (Real.exp_pos _).le) (Real.exp_pos _).le
    _=_:=by rw [mul_assoc,←Real.exp_add];congr 2;ring

/-- Fixed algebraic constant; no new existential choice or per-stage tuning. -/
def fullAgeConstant (Cgeometry K:ℝ):ℝ:=
  max (max 52 (12*Cgeometry^2+4)) (max (14*K+12) 7)

/-- The retained true entry/rate/dynamics packets precede full-age growth. -/
def FullAgeImpulseData (T q L δ Tplus Cgeometry K ta sout S:ℝ) (N nPrev:ℕ)
    (Ω:ℝ→Plane→ℝ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  let n:=nPrev+1
  let τ:=Scales.tau q L n
  let Γ:=Scales.Gamma q L n
  let d:=Scales.d q L n
  let te:=time ta τ sout
  let H:=256*Scales.h L^Scales.beta q*Scales.R L nPrev^(Scales.nu q-3)
  let I:=TransportMoment.centroid
    (ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ n))
  TriggeredEntryData q L δ Tplus (max 52 (12*Cgeometry^2+4)) n N μ ta ∧
  (∀σ∈Icc (0:ℝ) S,time te τ σ∈Ioo (0:ℝ) T→ImpulseRateData q L N nPrev μ te K σ) ∧
  (OriginalImpulseDynamicsData T q L N nPrev Ω μ ∧
    ∀σ∈Icc (0:ℝ) S,StageGrowthData q L nPrev μ te K σ) ∧
  ∀σ∈Icc (0:ℝ) S,
    let t:=time te τ σ
    ‖I t‖≤fullAgeConstant Cgeometry K*Real.exp 64*H*(Γ*d^2*t+Γ^2*t^2)

theorem full_age_at {T q L B δ Tplus Cgeometry K ta S:ℝ} {N nPrev:ℕ}
    {hq0:1<q} (hT:0<T) (hT1:T≤1) (hq:3≤q) (hL:Real.log 8≤L) (hK:16≤K) (hta:0≤ta) (hS:0<S)
    (hnN:nPrev+1≤N) (p:Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he:TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ sout:ℝ)
    (hSout:sout∈Icc (0:ℝ) Tplus)
    (hEnd:time ta (Scales.tau q L (nPrev+1)) sout+Scales.tau q L (nPrev+1)*S≤T):
    let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let te:=time ta (Scales.tau q L (nPrev+1)) sout
    ∀(_hEntry:TriggeredEntryData q L δ Tplus (max 52 (12*Cgeometry^2+4)) (nPrev+1) N μ ta)
      (_hRate:∀σ∈Icc (0:ℝ) S,time te (Scales.tau q L (nPrev+1)) σ∈Ioo (0:ℝ) T→
        ImpulseRateData q L N nPrev μ te K σ)
      (Z:ℝ→Plane),
      (∀t∈Icc (0:ℝ) ta,∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t x=0)→
      (∀t∈Icc (0:ℝ) ta,∀i,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (center (μ (nPrev+1) i t)) (Scales.d q L (nPrev+1))→μ (nPrev+1) i t x=0)→
      (∀t∈Icc (0:ℝ) ta,∃a:FullChartSmooth.Parameters,a.1∈smallSaddleBox ∧‖a.2.2‖≤1/16 ∧
        CenteredChart.axesCLM (fun i=>center (CanonicalSpatialRescaling.density (Scales.d q L (nPrev+1)) 1
          (μ (nPrev+1) i t)))=FullChartSmooth.inverseTuple a)→
      FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N nPrev (e ψ).vorticity μ:=by
  dsimp only
  intro hEntry hRate Z hcarrier hCore hChart
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let d:=Scales.d q L (nPrev+1)
  let τ:=Scales.tau q L (nPrev+1)
  let Γ:=Scales.Gamma q L (nPrev+1)
  let te:=time ta τ sout
  let H:=256*Scales.h L^Scales.beta q*Scales.R L nPrev^(Scales.nu q-3)
  let M:=64*Scales.h L^Scales.beta q
  let Centry:=max 52 (12*Cgeometry^2+4)
  let C0:=fullAgeConstant Cgeometry K
  let I:=TransportMoment.centroid
    (ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ (nPrev+1)))
  have hτ:0<τ:=Scales.tau_pos q L (nPrev+1)
  have hΓ:0<Γ:=Scales.Gamma_pos q L (nPrev+1)
  have hte:0≤te:=add_nonneg hta (mul_nonneg hτ.le hSout.1)
  have hPrefix:=hEntry p v he ψ rfl nPrev rfl Z hcarrier hCore hChart
  have hEntryBound:=hPrefix.2 sout hSout
  obtain ⟨hFlow,hTr,hΩ1,hΩTop,hInit,hTags,hProps,hPad⟩:=
    TriggeredHierarchyFiniteTagDataC1.properties p v he ψ
  have hPartition:TriggeredHierarchyInitialData.initial q L B p v ψ=ᵐ[volume]
      HierarchyVelocitySplitting.density q L N strength μ0:=Eventually.of_forall (congrFun hInit)
  have h1 (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ0 j i) 1 volume:=(hProps j hj i).1
  have hTop (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ0 j i) ⊤ volume:=(hProps j hj i).2.1
  have hCS (j:ℕ) (hj:j≤N) (i:Fin 4):HasCompactSupport (μ0 j i):=(hProps j hj i).2.2.2.2.1
  have hMu (j:ℕ) (hj:j≤N) (i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ j i))
      (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane)):=
    (hProps j hj i).2.2.2.2.2
  have hFlowT:=hFlow.restrict hT.le hT1
  have hTagsT (j:ℕ) (_hj:j≤N) (i:Fin 4):Flow.ExactTransportOn T (μ j i) (μ0 j i) (e ψ).flow:=
    (hTags j i).restrict hT1
  have hMuT (j:ℕ) (hj:j≤N) (i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ j i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hMu j hj i) hT1
  have hStages:=stage_from_same_rate hT hK hte hS hEnd hnN
    hFlowT (hTr.restrict hT1) hΩ1 hΩTop μ μ0 hTagsT hPartition h1 hTop hCS hMuT hRate
  refine ⟨hEntry,hRate,hStages,?_⟩
  intro σ hσ
  let t:=time te τ σ
  have hu:0≤τ*σ:=mul_nonneg hτ.le hσ.1
  have ht0:0≤t:=add_nonneg hte hu
  have ht1:t≤1:=by
    change te+τ*σ≤1
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hσ.2 hτ.le)).trans (hEnd.trans hT1)
  have hhPow:=Real.rpow_pos_of_pos (Scales.h_pos L) (Scales.beta q)
  have hRPow:=Real.rpow_pos_of_pos (Scales.R_pos L nPrev) (Scales.nu q-3)
  have hH:0≤H:=by dsimp only [H];positivity
  have hM:0≤M:=by dsimp only [M];positivity
  have hX:0≤H*Γ*d^2:=by positivity
  have hZ:0≤H*Γ^2:=by positivity
  have hA:0≤14*K+12:=by linarith only [hK]
  have hEC:Centry≤C0:=le_max_left _ _
  have hAC:14*K+12≤C0:=(le_max_left (14*K+12) 7).trans (le_max_right _ _)
  have h7:7≤C0:=(le_max_right (14*K+12) 7).trans (le_max_right _ _)
  have hScalar:=full_age_scalar hX hZ hM hte hu hA hEC hAC h7
  have hStage:=hStages.2 σ hσ
  dsimp only [StageGrowthData] at hStage
  have hStart:‖I t‖≤
      (Centry*H*Γ*d^2*te*Real.exp (M*te)+H*Γ*((14*K+12)*d^2*(τ*σ)+7*Γ*(τ*σ)^2))*
        Real.exp (M*(τ*σ)):=by
    exact hStage.trans (mul_le_mul_of_nonneg_right
      (add_le_add hEntryBound le_rfl) (Real.exp_pos _).le)
  have hFull:‖I t‖≤C0*H*(Γ*d^2*t+Γ^2*t^2)*Real.exp (M*t):=by
    apply hStart.trans
    change _≤C0*H*(Γ*d^2*(te+τ*σ)+Γ^2*(te+τ*σ)^2)*Real.exp (M*(te+τ*σ))
    convert hScalar using 1 <;> ring
  have hβ:Scales.h L^Scales.beta q≤1:=by
    rw [Scales.h,←Real.exp_mul,Real.exp_le_one_iff]
    nlinarith only [mul_nonneg (Scales.L_pos_of_log_eight_le hL).le (Scales.beta_pos hq).le]
  have hExp:Real.exp (M*t)≤Real.exp 64:=by
    apply Real.exp_le_exp.mpr
    have hx:Scales.h L^Scales.beta q*t≤1:=(mul_le_mul_of_nonneg_left ht1 hhPow.le).trans (by simpa only [mul_one] using hβ)
    change 64*Scales.h L^Scales.beta q*t≤64
    nlinarith only [hx]
  have hC0:0≤C0:=by linarith only [h7]
  calc
    ‖I t‖≤C0*H*(Γ*d^2*t+Γ^2*t^2)*Real.exp (M*t):=hFull
    _≤C0*H*(Γ*d^2*t+Γ^2*t^2)*Real.exp 64:=
      mul_le_mul_of_nonneg_left hExp (by positivity)
    _=C0*Real.exp 64*H*(Γ*d^2*t+Γ^2*t^2):=by ring

end EulerLean.Patch.TriggeredOutgoingFullAgeImpulseHelper
