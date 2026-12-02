import EulerLean.Patch.ActualReceiverMeanFixedEpsilonDipoleC1
import EulerLean.Patch.MatchedOutgoingMomentOrigin

/-!
# Fixed-epsilon payment for the actual signed moment origin change

Printed44 and58. Same current signed impulse and original exterior pole;
the genuine donor unsigned mean does not reset the physical age. The
actual macroballs pay the displacement-to-distance ratio before integration.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualReceiverMeanMomentOriginWeightedHelper
open Set Filter MeasureTheory Euler TransportMoment CorrectedEnergyStatic
open Vortex ConfigurationField KernelGradient CanonicalSpatialRescaling ComplexMomentTensor
open Vortex.SignedMoment Vortex.RemoteGradient TriggeredOutgoingFullAgeImpulseHelper SourceNormalizationJetsC1
open QuietHierarchyEulerParameterFamily (Parameters)
open ActualCurrentDipoleWeightedHelper ActualReceiverMeanFixedEpsilonDipoleHelper
open CurrentWeightedDifferenceIntegral
open scoped ENNReal Topology

def donorCenter (q L:ℝ) (k:ℕ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (te s:ℝ):Plane:=
  SourceRigidResidual.mean (fun i=>center (density (Scales.d q L k) 1
    (μ (k+1) i (time te (Scales.tau q L k) s))))

def originOperator (T q L:ℝ) (k:ℕ) (Ω:ℝ→Plane→ℝ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (te s:ℝ):Plane→L[ℝ]Plane:=
  let t:=time te (Scales.tau q L k) s
  let b:=(Scales.d q L k)⁻¹ •
    CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L (k+1)) (μ (k+1)) te t
  let c:=donorCenter q L k μ te s
  let z:=(Scales.d q L k)⁻¹ • meanObserver q L k μ te s-b
  let γ:=Scales.Gamma q L (k+1)/Scales.Gamma q L k
  let ω:=ClusterEnergy.vorticity (fun i=>γ*strength i)
    (fun i=>density (Scales.d q L k) 1 (μ (k+1) i t))
  thirdContraction z (tensorMoment ω c)-thirdContraction z (tensorMoment ω b)

def originQuotient (T q L:ℝ) (k:ℕ) (Ω:ℝ→Plane→ℝ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (te s:ℝ):ℝ:=
  ‖originOperator T q L k Ω μ te s‖/Scales.epsilon q L k

theorem weighted_origin_at_mean {lambda:ℝ} (hlambda:0<lambda):
    ∃C>0,∀{T q L B δ Tplus Cgeometry K ta S U rn ap Rpair Cpair Cgrow E aRef C₀:ℝ}
      {N k:ℕ} {hq0:1<q}
      (_hT:0<T) (_hT1:T≤1) (_hq:3≤q) (_hL:Real.log 8≤L)
      (_hScale:Real.log 2≤3*Scales.alpha q*L) (_hδ:0<δ) (_hδmax:δ≤1/64)
      (_hSmall:136*Scales.h L^Scales.beta q<δ) (_hta:0≤ta) (_hS:0<S)
      (_hnN:k+1≤N) (p:Parameters q L B N) {u:ℝ→VortexState} (_ha:aRef<0)
      (_hsource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K aRef C₀ u)
      {e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
      (_he:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ sout:ℝ) (_hSout:0≤sout)
      (_hEnd:time ta (Scales.tau q L (k+1)) sout+Scales.tau q L (k+1)*S≤T)
      (_hU:0≤U) (_hUS:U≤Scales.timeRatio q L k*S) (_hCg:0≤Cgrow) (_hE:E≤1) (rot:Circle),
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let Ω:=(e ψ).vorticity
      let te:=time ta (Scales.tau q L (k+1)) sout
      let Z:=TransportedCanonicalReference.reference T Ω
      let X:=meanObserver q L k μ te
      let J:=quotient T q L k Ω μ te X
      let F:=fixedQuotient T q L k Ω μ te
      let c:=donorCenter q L k μ te
      let b:=fun s=>(Scales.d q L k)⁻¹ •
        CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L (k+1)) (μ (k+1)) te
          (time te (Scales.tau q L k) s)
      let z:=fun s=>(Scales.d q L k)⁻¹ • X s-b s
      let G:=originQuotient T q L k Ω μ te
      ∀(_hStage:MatchedTriggeredOutgoingImpulse.OutgoingStageData q L T te S rn ap Rpair Cpair Cgrow K E N (k+1) Ω μ u rot)
        (_hFull:FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ)
        (_hcarrier:∀t∈Icc (0:ℝ) T,∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
          x∉Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t x=0)
        (a:ℝ→ℝ) (_hA:Integrable a ((volume:Measure ℝ).restrict (Icc 0 U)))
        (_hLower:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 U)),lambda/2≤a s),
      (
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
          (Scales.positionRatio q L k)^2*(1+te/Scales.tau q L k)^2      ) ∧
      AbsolutelyContinuousOnInterval (SourceMeanCenter.center (μ (k+1))) 0 T ∧
      ContinuousOn c (Icc (0:ℝ) U) ∧
      (∀s∈Icc (0:ℝ) U,
        let t:=time te (Scales.tau q L k) s
        let γ:=Scales.Gamma q L (k+1)/Scales.Gamma q L k
        let ω:=ClusterEnergy.vorticity (fun i=>γ*strength i)
          (fun i=>density (Scales.d q L k) 1 (μ (k+1) i t))
        0<‖z s‖ ∧
        Integrable (fun y:Plane=>ω y • y) volume ∧
        Integrable (fun y:Plane=>ω y • tensor (y-b s) (y-b s)) volume ∧
        Integrable (fun y:Plane=>ω y • tensor (y-c s) (y-c s)) volume ∧
        originOperator T q L k Ω μ te s=
          antiLinear (6*Complex.I*star (c s-b s)*star (receiverImpulse q L k μ t)/(star (z s))^4) ∧
        G s=3*(‖c s-b s‖/‖z s‖)*F s ∧
        ‖c s-b s‖/‖z s‖≤6*δ*(Scales.R L (k+1)/Scales.R L k)) ∧
      ContinuousOn G (Icc (0:ℝ) U) ∧
      Integrable G ((volume:Measure ℝ).restrict (Icc 0 U)) ∧
      Integrable (fun s=>weight a s*G s) ((volume:Measure ℝ).restrict (Icc 0 U)) ∧
      (∫s in 0..U,weight a s*G s)≤
        (294912*δ*(Scales.R L (k+1)/Scales.R L k)*fullAgeConstant Cgeometry K*Real.exp 64*C)*
          (Scales.positionRatio q L k)^2*(1+te/Scales.tau q L k)^2:=by
  obtain ⟨C,hC,hPaid⟩:=weighted_fixed_at_mean hlambda
  refine ⟨C,hC,?_⟩
  intro T q L B δ Tplus Cgeometry K ta S U rn ap Rpair Cpair Cgrow E aRef C₀ N k hq0
    hT hT1 hq hL hScale hδ hδmax hSmall hta hS hnN p u ha hsource e he ψ sout hsout hEnd hU hUS hCg hE rot
  dsimp only
  intro hStage hFull hcarrier a hA hLower
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Ω:=(e ψ).vorticity
  let te:=time ta (Scales.tau q L (k+1)) sout
  let τR:=Scales.tau q L k
  let τD:=Scales.tau q L (k+1)
  let r:=Scales.timeRatio q L k
  let f:=fun s:ℝ=>time te τR s
  let Z:=TransportedCanonicalReference.reference T Ω
  let X:=meanObserver q L k μ te
  let F:=fixedQuotient T q L k Ω μ te
  let c:=donorCenter q L k μ te
  let ext:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L (k+1)) (μ (k+1)) te
  let b:=fun s:ℝ=>(Scales.d q L k)⁻¹ • ext (f s)
  let z:=fun s:ℝ=>(Scales.d q L k)⁻¹ • X s-b s
  let D:=fun s:ℝ=>‖z s‖
  let G:=originQuotient T q L k Ω μ te
  let Kgeom:=18*δ*(Scales.R L (k+1)/Scales.R L k)
  have hd:0<Scales.d q L k:=Scales.d_pos q L k
  have hτR:0<τR:=Scales.tau_pos q L k
  have hτD:0<τD:=Scales.tau_pos q L (k+1)
  have hr:0<r:=Scales.timeRatio_pos q L k
  have hte:0≤te:=add_nonneg hta (mul_nonneg hτD.le hsout)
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
  have hBase:=hPaid hT hT1 hq hL hScale hδ hδmax hSmall hta hS hnN p (u 0) he ψ sout hsout
    hEnd hU hUS hFull hcarrier a hA hLower
  obtain ⟨hFlow,hTr,hΩ1,hΩTop,hInit,hTags,hProps,hPad⟩:=
    TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hFlowT:=hFlow.restrict hT.le hT1
  have hTagsT (i:Fin 4):Flow.ExactTransportOn T (μ (k+1) i) (μ0 (k+1) i) (e ψ).flow:=
    (hTags (k+1) i).restrict hT1
  have hMuT (i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ (k+1) i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hProps (k+1) hnN i).2.2.2.2.2 hT1
  have hDonor:=CanonicalFourTagPairDynamicsC1.source_data hT hFlowT (hTr.restrict hT1) hΩ1 hΩTop
    (Scales.Gamma q L (k+1)) (μ (k+1)) (μ0 (k+1)) hTagsT
    (fun i=>(hProps (k+1) hnN i).1) (fun i=>(hProps (k+1) hnN i).2.1)
    (fun i=>(hProps (k+1) hnN i).2.2.2.2.1) hMuT
  have hMeanAC:AbsolutelyContinuousOnInterval (SourceMeanCenter.center (μ (k+1))) 0 T:=
    SourceMeanCenter.absolutelyContinuous_center (fun i=>(hDonor.1 i).1)
  have hNow (s:ℝ) (hs:s∈Icc (0:ℝ) U) (i:Fin 4):=
    IntervalClusterEnergy.transported_patch_properties (by norm_num : (0:ℝ)<1)
      hFlow (hTags (k+1) i) (hProps (k+1) hnN i).1 (hProps (k+1) hnN i).2.1
      (hProps (k+1) hnN i).2.2.1 (hProps (k+1) hnN i).2.2.2.1
      (t:=f s) ⟨(hTime s hs).1,(hTime s hs).2.trans hT1⟩
  have hCenter (s:ℝ) (hs:s∈Icc (0:ℝ) U) (i:Fin 4):=
    SourceProbabilityMoments.centroid hd (hNow s hs i).2.1
      (hcarrier (f s) (hTime s hs) (k+1) hnN i)
  have hcEq (s:ℝ) (hs:s∈Icc (0:ℝ) U):
      c s=(Scales.d q L k)⁻¹ • SourceMeanCenter.center (μ (k+1)) (f s):=by
    change SourceRigidResidual.mean (fun i=>center (density (Scales.d q L k) 1 (μ (k+1) i (f s))))=_
    have hcent (i:Fin 4):center (density (Scales.d q L k) 1 (μ (k+1) i (f s)))=
        (Scales.d q L k)⁻¹ • center (μ (k+1) i (f s)):=(hCenter s hs i).2.2
    simp_rw [hcent]
    simp only [SourceRigidResidual.mean,Vortex.centroid,SourceMeanCenter.center,
      SourceMeanCenter.mean,ClusterCorrectedTransport.centers,Fintype.card_fin,Fin.sum_univ_four,Complex.real_smul]
    push_cast
    ring
  have hf:ContinuousOn f (Icc (0:ℝ) U):=by dsimp only [f,time];fun_prop
  have hcc:ContinuousOn c (Icc (0:ℝ) U):=
    (((hMeanAC.continuousOn.mono Icc_subset_uIcc).comp hf hTime).const_smul
      ((Scales.d q L k)⁻¹)).congr hcEq
  have hMeanBall (s:ℝ) (hs:s∈Icc (0:ℝ) U):
      SourceMeanCenter.center (μ (k+1)) (f s)∈
        Metric.closedBall (Z (f s)+(Scales.R L (k+1):Plane)) (δ*Scales.R L (k+1)):=by
    apply HierarchyRecenteredExteriorBallC1.mean_mem_closedBall
    intro i
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall (hNow s hs i).1 (hNow s hs i).2.1
      (hNow s hs i).2.2.1 (hNow s hs i).2.2.2
      (mul_nonneg hδ.le (Scales.R_pos L (k+1)).le)
      (hcarrier (f s) (hTime s hs) (k+1) hnN i)).2.2
  have hPoint:=ActualCurrentImpulseDipolePaymentHelper.current_dipole_at hT hT1 hq hL hScale
    hδ hδmax hSmall hta hS hnN p (u 0) he ψ sout hsout hEnd hFull hcarrier
  have hOn:=MatchedOutgoingMomentOrigin.on_matched_stage hT hT1 hq hL hScale hδ hδmax hSmall
    hta hS hnN p ha hsource he ψ sout hsout hEnd hCg hE rot hStage hFull hcarrier
  have hXDouble (s:ℝ) (hs:s∈Icc (0:ℝ) U):X s∈Metric.closedBall
      (Z (f s)+(Scales.R L k:Plane)) (2*δ*Scales.R L k):=
    Metric.closedBall_subset_closedBall (by have hh:=mul_nonneg hδ.le (Scales.R_pos L k).le;linarith)
      (hBase.2.2.2.1 s hs)
  have hXNative (s:ℝ) (hs:s∈Icc (0:ℝ) U):X s∈Metric.closedBall
      (Z (time te τD (s/r))+(Scales.R L k:Plane)) (2*δ*Scales.R L k):=by
    rw [hClock s]
    exact hXDouble s hs
  have hAt (s:ℝ) (hs:s∈Icc (0:ℝ) U):=
    hPoint.2.2 (s/r) (hNative s hs) (X s) (hXNative s hs)
  have hD (s:ℝ) (hs:s∈Icc (0:ℝ) U):0<D s:=by
    have hh:=hAt s hs
    dsimp only at hh
    rw [hClock s] at hh
    exact hh.2.2.2.2.2.1
  have hRatio (s:ℝ) (hs:s∈Icc (0:ℝ) U):
      ‖c s-b s‖/D s≤6*δ*(Scales.R L (k+1)/Scales.R L k):=by
    have hLower:te≤f s:=le_add_of_nonneg_right (mul_nonneg hτR.le hs.1)
    have hb:=Metric.ball_subset_closedBall (hPoint.2.1 (f s) ⟨hLower,(hTime s hs).2⟩).2
    have hp:=hMeanBall s hs
    have hdiff:‖SourceMeanCenter.center (μ (k+1)) (f s)-ext (f s)‖≤3*δ*Scales.R L (k+1):=by
      have h1:=norm_sub_le_norm_sub_add_norm_sub
        (SourceMeanCenter.center (μ (k+1)) (f s)) (Z (f s)+(Scales.R L (k+1):Plane)) (ext (f s))
      have hm:‖SourceMeanCenter.center (μ (k+1)) (f s)-(Z (f s)+(Scales.R L (k+1):Plane))‖≤δ*Scales.R L (k+1):=by
        simpa only [Metric.mem_closedBall,dist_eq_norm] using hp
      have hext:‖(Z (f s)+(Scales.R L (k+1):Plane))-ext (f s)‖≤2*δ*Scales.R L (k+1):=by
        simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hb
      linarith only [h1,hm,hext]
    have hnorm:‖c s-b s‖≤3*δ*Scales.R L (k+1)/Scales.d q L k:=by
      rw [hcEq s hs]
      change ‖(Scales.d q L k)⁻¹ • SourceMeanCenter.center (μ (k+1)) (f s)-
        (Scales.d q L k)⁻¹ • ext (f s)‖≤_
      rw [←smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le]
      simpa only [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left hdiff (inv_pos.mpr hd).le
    have hh:=hAt s hs
    dsimp only at hh
    rw [hClock s] at hh
    have hLow:Scales.R L k/2≤D s*Scales.d q L k:=hh.2.2.2.2.2.2.1
    apply (div_le_iff₀ (hD s hs)).mpr
    have hRR:0<Scales.R L k:=Scales.R_pos L k
    have hRD:0<Scales.R L (k+1):=Scales.R_pos L (k+1)
    have hpay:=mul_le_mul_of_nonneg_left hLow
      (show 0≤6*δ*(Scales.R L (k+1)/Scales.R L k) by positivity)
    have hRp:0<Scales.R L k:=Scales.R_pos L k
    have heq:(6*δ*(Scales.R L (k+1)/Scales.R L k))*(Scales.R L k/2)=3*δ*Scales.R L (k+1):=by field_simp;ring
    rw [heq] at hpay
    have hnorm':‖c s-b s‖*Scales.d q L k≤3*δ*Scales.R L (k+1):=(le_div_iff₀ hd).mp hnorm
    exact (mul_le_mul_iff_of_pos_right hd).mp (by nlinarith only [hnorm',hpay])
  have hStageAt (s:ℝ) (hs:s∈Icc (0:ℝ) U):=
    hOn (s/r) (hNative s hs) (X s) (hXNative s hs)
  have hQ (s:ℝ) (hs:s∈Icc (0:ℝ) U):originOperator T q L k Ω μ te s=
      antiLinear (6*Complex.I*star (c s-b s)*star (receiverImpulse q L k μ (f s))/(star (z s))^4):=by
    have hh:=hStageAt s hs
    dsimp only at hh
    rw [hClock s] at hh
    exact hh.2.2.2.2.2.2.2.2.1
  have hF (s:ℝ) (hs:s∈Icc (0:ℝ) U):G s=3*(‖c s-b s‖/D s)*F s:=by
    have hn:‖originOperator T q L k Ω μ te s‖=
        6*‖c s-b s‖*‖receiverImpulse q L k μ (f s)‖/(D s)^4:=by
      rw [hQ s hs,norm_antiLinear]
      simp only [norm_div,norm_mul,norm_star,norm_pow]
      norm_num [D]
    have hp:‖antiLinear (-2*Complex.I*star (receiverImpulse q L k μ (f s))/(star (z s))^3)‖=
        2*‖receiverImpulse q L k μ (f s)‖/(D s)^3:=by
      norm_num [norm_antiLinear,norm_div,norm_mul,norm_star,norm_pow,D]
    change ‖originOperator T q L k Ω μ te s‖/Scales.epsilon q L k=
      3*(‖c s-b s‖/D s)*(‖antiLinear (-2*Complex.I*star (receiverImpulse q L k μ (f s))/(star (z s))^3)‖/Scales.epsilon q L k)
    rw [hn,hp]
    field_simp [(hD s hs).ne',(Scales.epsilon_pos (Scales.L_pos_of_log_eight_le hL) q k).ne']
    ring
  have hExterior:=CanonicalClusterExteriorReferenceC1.source_data hT hFlowT (hTr.restrict hT1) hΩ1 hΩTop
    (Scales.Gamma q L (k+1)) (μ (k+1)) (μ0 (k+1)) hTagsT
    (fun i=>(hProps (k+1) hnN i).1) (fun i=>(hProps (k+1) hnN i).2.1)
    (fun i=>(hProps (k+1) hnN i).2.2.2.2.1) hMuT ⟨hte,hteT⟩
  have hbC:ContinuousOn b (Icc (0:ℝ) U):=
    ((hExterior.2.2.2.2.2.2.1.comp hf hTime).const_smul ((Scales.d q L k)⁻¹))
  have hDC:ContinuousOn D (Icc (0:ℝ) U):=
    (((hBase.2.2.1).const_smul ((Scales.d q L k)⁻¹)).sub hbC).norm
  have hGC:ContinuousOn G (Icc (0:ℝ) U):=
    (((((hcc.sub hbC).norm.div hDC (fun s hs=>(hD s hs).ne')).const_mul 3).mul
      hBase.2.2.2.2.2.1)).congr hF
  have hGI:Integrable G ((volume:Measure ℝ).restrict (Icc 0 U)):=hGC.integrableOn_compact isCompact_Icc
  have hAI:IntervalIntegrable a volume 0 U:=(intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hA
  have hACa:=hAI.absolutelyContinuousOnInterval_intervalIntegral (c:=0) (by simp)
  have hwC:ContinuousOn (weight a) (Icc (0:ℝ) U):=(hACa.continuousOn.mono Icc_subset_uIcc).neg.rexp
  have hGWI:Integrable (fun s=>weight a s*G s) ((volume:Measure ℝ).restrict (Icc 0 U)):=
    (hwC.mul hGC).integrableOn_compact isCompact_Icc
  have hKgeom:0≤Kgeom:=by
    have hRR:0<Scales.R L k:=Scales.R_pos L k
    have hRD:0<Scales.R L (k+1):=Scales.R_pos L (k+1)
    dsimp only [Kgeom]
    positivity
  have hMajor (s:ℝ) (hs:s∈Icc (0:ℝ) U):weight a s*G s≤Kgeom*(weight a s*F s):=by
    rw [hF s hs]
    have hF0:0≤F s:=div_nonneg (norm_nonneg _) (Scales.epsilon_pos (Scales.L_pos_of_log_eight_le hL) q k).le
    have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRatio s hs) (by norm_num : (0:ℝ)≤3)) hF0
    have hw:0≤weight a s:=(Real.exp_pos _).le
    have hhh:=mul_le_mul_of_nonneg_left hh hw
    exact hhh.trans_eq (by dsimp only [Kgeom];ring)
  have hInt:=intervalIntegral.integral_mono_on hU
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hGWI)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hBase.2.2.2.2.2.2.2.1).const_mul Kgeom) hMajor
  refine ⟨hBase,hMeanAC,hcc,?_,hGC,hGI,hGWI,?_⟩
  · intro s hs
    have hh:=hStageAt s hs
    dsimp only at hh
    rw [hClock s] at hh
    exact ⟨hD s hs,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hQ s hs,hF s hs,hRatio s hs⟩
  · calc
      _≤∫s in 0..U,Kgeom*(weight a s*F s):=hInt
      _=Kgeom*(∫s in 0..U,weight a s*F s):=intervalIntegral.integral_const_mul _ _
      _≤Kgeom*((16384*fullAgeConstant Cgeometry K*Real.exp 64*C)*
          (Scales.positionRatio q L k)^2*(1+te/Scales.tau q L k)^2):=
        mul_le_mul_of_nonneg_left hBase.2.2.2.2.2.2.2.2 hKgeom
      _=(294912*δ*(Scales.R L (k+1)/Scales.R L k)*fullAgeConstant Cgeometry K*Real.exp 64*C)*
          (Scales.positionRatio q L k)^2*(1+te/Scales.tau q L k)^2:=by dsimp only [Kgeom];ring

end EulerLean.Patch.ActualReceiverMeanMomentOriginWeightedHelper
