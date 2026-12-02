import EulerLean.Patch.ActualCurrentDipoleWeightedC1
import EulerLean.Patch.HierarchyRecenteredExteriorBallC1

/-!
# Fixed-epsilon dipole cost at the true receiver mean

Printed44 and58. Original current probability/first moments and true mean
regularity precede the actual receiver query. Nominal and actual pole
distances are compared rather than identified; the exterior pole and full
physical age stay unchanged. This is a GIVEN FullAge component consumer.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualReceiverMeanFixedEpsilonDipoleHelper
open Set Filter MeasureTheory Euler TransportMoment CorrectedEnergyStatic
open Vortex ConfigurationField KernelGradient CanonicalSpatialRescaling
open TriggeredOutgoingFullAgeImpulseHelper SourceNormalizationJetsC1
open QuietHierarchyEulerParameterFamily (Parameters)
open ActualCurrentDipoleWeightedHelper CurrentWeightedDifferenceIntegral
open scoped ENNReal Topology

def meanObserver (q L:ℝ) (k:ℕ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (te s:ℝ):Plane:=
  SourceMeanCenter.center (μ k) (time te (Scales.tau q L k) s)

def fixedQuotient (T q L:ℝ) (k:ℕ) (Ω:ℝ→Plane→ℝ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (te s:ℝ):ℝ:=
  let t:=time te (Scales.tau q L k) s
  let c:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L (k+1)) (μ (k+1)) te
  let z:=(Scales.d q L k)⁻¹ • meanObserver q L k μ te s-(Scales.d q L k)⁻¹ • c t
  ‖antiLinear (-2*Complex.I*star (receiverImpulse q L k μ t)/(star z)^3)‖/Scales.epsilon q L k

private theorem epsilon_comparison {q L Dact:ℝ} {k:ℕ} (hL:0<L) (hD:0<Dact)
    (hLow:Scales.R L k/2≤Dact*Scales.d q L k):
    let γ:=Scales.Gamma q L (k+1)/Scales.Gamma q L k
    0<Scales.epsilon q L k ∧ 0<γ^2/Dact^4 ∧
      γ^2/Dact^4≤16*Scales.epsilon q L k:=by
  dsimp only
  let γ:=Scales.Gamma q L (k+1)/Scales.Gamma q L k
  have hγ:0<γ:=div_pos (Scales.Gamma_pos q L (k+1)) (Scales.Gamma_pos q L k)
  have hNom:0<Scales.D q L k:=Scales.D_pos hL q k
  have hRatio:Scales.sigma q L k^(2*Scales.beta q)=γ^2:=by
    dsimp only [γ]
    rw [Scales.Gamma_succ_div_Gamma,show 2*Scales.beta q=Scales.beta q*2 by ring,
      Real.rpow_mul (Scales.sigma_pos q L k).le,Real.rpow_two]
  have hE:Scales.epsilon q L k=γ^2/(Scales.D q L k)^4:=by
    rw [Scales.epsilon,hRatio,zpow_neg,zpow_ofNat]
    rfl
  have hNomBound:Scales.D q L k≤2*Dact:=by
    rw [Scales.D]
    apply (div_le_iff₀ (Scales.d_pos q L k)).mpr
    have hNext:0≤Scales.R L (k+1):=(Scales.R_pos L (k+1)).le
    linarith only [hLow,hNext]
  have hPow:(Scales.D q L k)^4≤(2*Dact)^4:=pow_le_pow_left₀ hNom.le hNomBound 4
  refine ⟨Scales.epsilon_pos hL q k,by positivity,?_⟩
  rw [hE]
  calc
    γ^2/Dact^4≤(16*γ^2)/(Scales.D q L k)^4:=by
      apply (div_le_div_iff₀ (pow_pos hD 4) (pow_pos hNom 4)).mpr
      calc
        γ^2*(Scales.D q L k)^4≤γ^2*(2*Dact)^4:=mul_le_mul_of_nonneg_left hPow (sq_nonneg γ)
        _=(16*γ^2)*Dact^4:=by ring
    _=16*(γ^2/(Scales.D q L k)^4):=by ring

theorem weighted_fixed_at_mean {lambda:ℝ} (hlambda:0<lambda):
    ∃C>0,∀{T q L B δ Tplus Cgeometry K ta S U:ℝ} {N k:ℕ} {hq0:1<q}
      (_hT:0<T) (_hT1:T≤1) (_hq:3≤q) (_hL:Real.log 8≤L)
      (_hScale:Real.log 2≤3*Scales.alpha q*L) (_hδ:0<δ) (_hδmax:δ≤1/64)
      (_hSmall:136*Scales.h L^Scales.beta q<δ) (_hta:0≤ta) (_hS:0<S)
      (_hnN:k+1≤N) (p:Parameters q L B N) (v:VortexState)
      {e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p v ψ)}
      (_he:TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ sout:ℝ) (_hSout:0≤sout)
      (_hEnd:time ta (Scales.tau q L (k+1)) sout+Scales.tau q L (k+1)*S≤T)
      (_hU:0≤U) (_hUS:U≤Scales.timeRatio q L k*S),
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
      let Ω:=(e ψ).vorticity
      let te:=time ta (Scales.tau q L (k+1)) sout
      let Z:=TransportedCanonicalReference.reference T Ω
      let X:=meanObserver q L k μ te
      let J:=quotient T q L k Ω μ te X
      let F:=fixedQuotient T q L k Ω μ te
      ∀(_hFull:FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ)
        (_hcarrier:∀t∈Icc (0:ℝ) T,∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
          x∉Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t x=0)
        (a:ℝ→ℝ) (_hA:Integrable a ((volume:Measure ℝ).restrict (Icc 0 U)))
        (_hLower:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 U)),lambda/2≤a s),
        (FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ ∧
          ContinuousOn J (Icc (0:ℝ) U) ∧
          Integrable J ((volume:Measure ℝ).restrict (Icc 0 U)) ∧
          Integrable (fun s=>weight a s*J s) ((volume:Measure ℝ).restrict (Icc 0 U)) ∧
          (∫s in 0..U,weight a s*J s)≤(1024*fullAgeConstant Cgeometry K*Real.exp 64*C)*
            (Scales.positionRatio q L k)^2*(1+te/Scales.tau q L k)^2) ∧
        AbsolutelyContinuousOnInterval (SourceMeanCenter.center (μ k)) 0 T ∧
        ContinuousOn X (Icc (0:ℝ) U) ∧
        (∀s∈Icc (0:ℝ) U,X s∈Metric.closedBall
          (Z (time te (Scales.tau q L k) s)+(Scales.R L k:Plane)) (δ*Scales.R L k)) ∧
        (∀s∈Icc (0:ℝ) U,F s≤16*J s) ∧
        ContinuousOn F (Icc (0:ℝ) U) ∧
        Integrable F ((volume:Measure ℝ).restrict (Icc 0 U)) ∧
        Integrable (fun s=>weight a s*F s) ((volume:Measure ℝ).restrict (Icc 0 U)) ∧
        (∫s in 0..U,weight a s*F s)≤(16384*fullAgeConstant Cgeometry K*Real.exp 64*C)*
          (Scales.positionRatio q L k)^2*(1+te/Scales.tau q L k)^2:=by
  obtain ⟨C,hC,hWeighted⟩:=weighted_current_dipole hlambda
  refine ⟨C,hC,?_⟩
  intro T q L B δ Tplus Cgeometry K ta S U N k hq0 hT hT1 hq hL hScale hδ hδmax hSmall
    hta hS hnN p v e he ψ sout hSout hEnd hU hUS
  dsimp only
  intro hFull hcarrier a hA hLower
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let Ω:=(e ψ).vorticity
  let te:=time ta (Scales.tau q L (k+1)) sout
  let τR:=Scales.tau q L k
  let τD:=Scales.tau q L (k+1)
  let r:=Scales.timeRatio q L k
  let f:=fun s:ℝ=>time te τR s
  let X:=meanObserver q L k μ te
  let c:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L (k+1)) (μ (k+1)) te
  let D:=fun s:ℝ=>‖(Scales.d q L k)⁻¹ • X s-(Scales.d q L k)⁻¹ • c (f s)‖
  let γ:=Scales.Gamma q L (k+1)/Scales.Gamma q L k
  let E:=fun s:ℝ=>γ^2/(D s)^4
  let J:=quotient T q L k Ω μ te X
  let F:=fixedQuotient T q L k Ω μ te
  have hk:k≤N:=(Nat.le_succ k).trans hnN
  have hτR:0<τR:=Scales.tau_pos q L k
  have hτD:0<τD:=Scales.tau_pos q L (k+1)
  have hr:0<r:=Scales.timeRatio_pos q L k
  have hte:0≤te:=add_nonneg hta (mul_nonneg hτD.le hSout)
  have hteT:te≤T:=(le_add_of_nonneg_right (mul_nonneg hτD.le hS.le)).trans hEnd
  have hClock (s:ℝ):time te τD (s/r)=f s:=by
    dsimp only [time,f,r,Scales.timeRatio,τD,τR]
    field_simp [(Scales.tau_pos q L (k+1)).ne',(Scales.tau_pos q L k).ne']
  have hNative (s:ℝ) (hs:s∈Icc (0:ℝ) U):s/r∈Icc (0:ℝ) S:=
    ⟨div_nonneg hs.1 hr.le,(div_le_iff₀ hr).mpr (by simpa only [mul_comm] using hs.2.trans hUS)⟩
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) U):f s∈Icc (0:ℝ) T:=by
    rw [←hClock s]
    exact ⟨add_nonneg hte (mul_nonneg hτD.le (hNative s hs).1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hNative s hs).2 hτD.le)).trans hEnd⟩
  obtain ⟨hFlow,hTr,hΩ1,hΩTop,hInit,hTags,hProps,hPad⟩:=
    TriggeredHierarchyFiniteTagDataC1.properties p v he ψ
  have hFlowT:=hFlow.restrict hT.le hT1
  have hTagsT (j:ℕ) (i:Fin 4):Flow.ExactTransportOn T (μ j i) (μ0 j i) (e ψ).flow:=
    (hTags j i).restrict hT1
  have hMuT (j:ℕ) (hj:j≤N) (i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ j i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hProps j hj i).2.2.2.2.2 hT1
  have hReceiver:=CanonicalFourTagPairDynamicsC1.source_data hT hFlowT (hTr.restrict hT1) hΩ1 hΩTop
    (Scales.Gamma q L k) (μ k) (μ0 k) (hTagsT k)
    (fun i=>(hProps k hk i).1) (fun i=>(hProps k hk i).2.1)
    (fun i=>(hProps k hk i).2.2.2.2.1) (hMuT k hk)
  have hMeanAC:AbsolutelyContinuousOnInterval (SourceMeanCenter.center (μ k)) 0 T:=
    SourceMeanCenter.absolutelyContinuous_center (fun i=>(hReceiver.1 i).1)
  have hf:ContinuousOn f (Icc (0:ℝ) U):=by dsimp only [f,time];fun_prop
  have hXC:ContinuousOn X (Icc (0:ℝ) U):=
    (hMeanAC.continuousOn.mono Icc_subset_uIcc).comp hf hTime
  have hMeanBall (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      SourceMeanCenter.center (μ k) t∈Metric.closedBall
        (TransportedCanonicalReference.reference T Ω t+(Scales.R L k:Plane)) (δ*Scales.R L k):=by
    have hCenter (i:Fin 4):Integrable (fun x:Plane=>μ k i t x • x) volume ∧
        ‖(∫x:Plane,μ k i t x • x)-(TransportedCanonicalReference.reference T Ω t+(Scales.R L k:Plane))‖≤δ*Scales.R L k ∧
        (∫x:Plane,μ k i t x • x)∈Metric.closedBall
          (TransportedCanonicalReference.reference T Ω t+(Scales.R L k:Plane)) (δ*Scales.R L k):=by
      have hp:=ActiveTransportTransfer.properties_of_original_transport (hFlowT.inverse_at t ht)
        (hTagsT k i t ht) (memLp_one_iff_integrable.mp (hProps k hk i).1) (hProps k hk i).2.2.1
      have hCur1:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlowT (hTagsT k i) (hProps k hk i).1 t ht).1
      have hCurTop:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlowT (hTagsT k i) (hProps k hk i).2.1 t ht).1
      exact SourceProbabilityCentroidBall.centroid_mem_closedBall hCur1 hCurTop hp.2.1
        (hp.2.2.trans (hProps k hk i).2.2.2.1) (mul_nonneg hδ.le (Scales.R_pos L k).le)
        (hcarrier t ht k hk i)
    exact HierarchyRecenteredExteriorBallC1.mean_mem_closedBall (fun i=>(hCenter i).2.2)
  have hXBall (s:ℝ) (hs:s∈Icc (0:ℝ) U):X s∈Metric.closedBall
      (TransportedCanonicalReference.reference T Ω (f s)+(Scales.R L k:Plane)) (δ*Scales.R L k):=
    hMeanBall (f s) (hTime s hs)
  have hXDouble (s:ℝ) (hs:s∈Icc (0:ℝ) U):X s∈Metric.closedBall
      (TransportedCanonicalReference.reference T Ω (f s)+(Scales.R L k:Plane)) (2*δ*Scales.R L k):=
    Metric.closedBall_subset_closedBall (by have hh:=mul_nonneg hδ.le (Scales.R_pos L k).le;linarith) (hXBall s hs)
  have hW:=hWeighted hT hT1 hq hL hScale hδ hδmax hSmall hta hS hnN p v he ψ sout hSout
    hEnd hU hUS hFull hcarrier X hXC hXDouble a hA hLower
  have hPoint:=ActualCurrentImpulseDipolePaymentHelper.current_dipole_at hT hT1 hq hL hScale
    hδ hδmax hSmall hta hS hnN p v he ψ sout hSout hEnd hFull hcarrier
  have hCmp (s:ℝ) (hs:s∈Icc (0:ℝ) U):0<D s ∧ 0<Scales.epsilon q L k ∧ 0<E s ∧
      E s≤16*Scales.epsilon q L k:=by
    have hx:=hXDouble s hs
    rw [←hClock s] at hx
    have hh:=hPoint.2.2 (s/r) (hNative s hs) (X s) hx
    dsimp only at hh
    rw [hClock s] at hh
    obtain ⟨_,_,_,_,_,hD,hLow,_,_,_⟩:=hh
    have hc:=epsilon_comparison (Scales.L_pos_of_log_eight_le hL) hD hLow
    exact ⟨hD,hc⟩
  have hExterior:=CanonicalClusterExteriorReferenceC1.source_data hT hFlowT (hTr.restrict hT1) hΩ1 hΩTop
    (Scales.Gamma q L (k+1)) (μ (k+1)) (μ0 (k+1)) (hTagsT (k+1))
    (fun i=>(hProps (k+1) hnN i).1) (fun i=>(hProps (k+1) hnN i).2.1)
    (fun i=>(hProps (k+1) hnN i).2.2.2.2.1) (hMuT (k+1) hnN) ⟨hte,hteT⟩
  have hc:ContinuousOn c (Icc (0:ℝ) T):=hExterior.2.2.2.2.2.2.1
  have hDC:ContinuousOn D (Icc (0:ℝ) U):=
    ((hXC.const_smul ((Scales.d q L k)⁻¹)).sub
      ((hc.comp hf hTime).const_smul ((Scales.d q L k)⁻¹))).norm
  have hEC:ContinuousOn E (Icc (0:ℝ) U):=
    continuousOn_const.div (hDC.pow 4) (fun s hs=>pow_ne_zero 4 (hCmp s hs).1.ne')
  have hFEq (s:ℝ) (hs:s∈Icc (0:ℝ) U):F s=(J s*E s)/Scales.epsilon q L k:=by
    change _=(_/(E s)*E s)/_
    rw [div_mul_cancel₀ _ (hCmp s hs).2.2.1.ne']
    rfl
  have hFC:ContinuousOn F (Icc (0:ℝ) U):=
    ((hW.2.1.mul hEC).div_const (Scales.epsilon q L k)).congr hFEq
  have hFLe (s:ℝ) (hs:s∈Icc (0:ℝ) U):F s≤16*J s:=by
    have hJ0:0≤J s:=div_nonneg (norm_nonneg _) (hCmp s hs).2.2.1.le
    rw [hFEq s hs,mul_div_assoc]
    have hh: E s/Scales.epsilon q L k≤16:=
      (div_le_iff₀ (hCmp s hs).2.1).mpr (by simpa only [mul_comm] using (hCmp s hs).2.2.2)
    exact (mul_le_mul_of_nonneg_left hh hJ0).trans_eq (mul_comm _ _)
  have hFI:Integrable F ((volume:Measure ℝ).restrict (Icc 0 U)):=hFC.integrableOn_compact isCompact_Icc
  have hAI:IntervalIntegrable a volume 0 U:=(intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hA
  have hACa:=hAI.absolutelyContinuousOnInterval_intervalIntegral (c:=0) (by simp)
  have hwC:ContinuousOn (weight a) (Icc (0:ℝ) U):=(hACa.continuousOn.mono Icc_subset_uIcc).neg.rexp
  have hFWI:Integrable (fun s=>weight a s*F s) ((volume:Measure ℝ).restrict (Icc 0 U)):=
    (hwC.mul hFC).integrableOn_compact isCompact_Icc
  have hMajor (s:ℝ) (hs:s∈Icc (0:ℝ) U):weight a s*F s≤16*(weight a s*J s):=by
    have hw:0≤weight a s:=(Real.exp_pos _).le
    simpa only [mul_assoc,mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_left (hFLe s hs) hw
  have hInt:=intervalIntegral.integral_mono_on hU
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hFWI)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hW.2.2.2.1).const_mul 16) hMajor
  refine ⟨hW,hMeanAC,hXC,hXBall,hFLe,hFC,hFI,hFWI,?_⟩
  calc
    _≤∫s in 0..U,16*(weight a s*J s):=hInt
    _=16*(∫s in 0..U,weight a s*J s):=intervalIntegral.integral_const_mul _ _
    _≤16*((1024*fullAgeConstant Cgeometry K*Real.exp 64*C)*
        (Scales.positionRatio q L k)^2*(1+te/Scales.tau q L k)^2):=
      mul_le_mul_of_nonneg_left hW.2.2.2.2 (by norm_num)
    _=(16384*fullAgeConstant Cgeometry K*Real.exp 64*C)*
        (Scales.positionRatio q L k)^2*(1+te/Scales.tau q L k)^2:=by ring

end EulerLean.Patch.ActualReceiverMeanFixedEpsilonDipoleHelper
