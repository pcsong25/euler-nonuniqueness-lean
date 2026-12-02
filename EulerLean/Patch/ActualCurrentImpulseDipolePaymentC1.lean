import EulerLean.Patch.GivenTriggeredOutgoingFullAgeImpulseC1
import EulerLean.Patch.ActualReceiverDonorPoleDistanceC1
import EulerLean.Patch.ActualDonorReceiverMomentRescaling
import EulerLean.Vortex.NonzeroImpulsePairExpansion

/-!
# PRIVATE actual current-impulse dipole in the receiver clock

Printed43--44 and58,(5.22). The SAME given full-age output is retained;
original TagData and macro guards derive the actual exterior-pole bounds.
Genuine first integrals precede the actual receiver impulse identity.
The pointwise payment uses full physical age, with no zero-current-impulse,
pole replacement, phase interpretation or coherent selected-factory claim.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualCurrentImpulseDipolePaymentHelper
open Set Filter MeasureTheory Euler TransportMoment CorrectedEnergyStatic
open Vortex ConfigurationField KernelGradient CanonicalSpatialRescaling
open TriggeredOutgoingFullAgeImpulseHelper SourceNormalizationJetsC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

private theorem receiver_first {dR ΓR ΓD:ℝ} (hd:0<dR) (_hΓR:0<ΓR)
    (μ:Fin 4→Plane→ℝ)
    (hI:Integrable (fun x:Plane=>ClusterEnergy.vorticity (fun i=>ΓD*strength i) μ x • x) volume):
    let ω:=ClusterEnergy.vorticity (fun i=>ΓD*strength i) μ
    let νR:=fun i=>density dR 1 (μ i)
    let ωR:=ClusterEnergy.vorticity (fun i=>(ΓD/ΓR)*strength i) νR
    Integrable (fun y:Plane=>ωR y • y) volume ∧
      (∫y:Plane,ωR y • y)=(ΓR*dR)⁻¹ • (∫x:Plane,ω x • x):=by
  dsimp only
  let ω:=ClusterEnergy.vorticity (fun i=>ΓD*strength i) μ
  let ωR:=ClusterEnergy.vorticity (fun i=>(ΓD/ΓR)*strength i)
    (fun i=>density dR 1 (μ i))
  have hChange:=SpatialDensityMoments.first_moment hd hI
  have hEq (y:Plane):ωR y=ΓR⁻¹*density dR 1 ω y:=by
    dsimp only [ωR,ω,ClusterEnergy.vorticity,density]
    simp only [div_one,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hWeight (y:Plane):ωR y • y=ΓR⁻¹ • (density dR 1 ω y • y):=by
    rw [hEq,mul_smul]
  refine ⟨(hChange.1.smul ΓR⁻¹).congr (Eventually.of_forall fun y=>(hWeight y).symm),?_⟩
  rw [integral_congr_ae (Eventually.of_forall hWeight),integral_smul]
  change ΓR⁻¹ • center (density dR 1 ω)=(ΓR*dR)⁻¹ • center ω
  rw [hChange.2,smul_smul,mul_inv_rev,mul_comm ΓR⁻¹ dR⁻¹]

private theorem dipole_scalar {dR ΓR dD ΓD R H C t D p:ℝ}
    (hdR:0<dR) (hΓR:0<ΓR) (hdD:0<dD) (hΓD:0<ΓD) (hR:0<R)
    (hD:0<D) (hH:0≤H) (hC:0≤C) (ht:0≤t)
    (hUpper:D*dR≤2*R) (hClock:(dR^2/ΓR)*R*H=256*p^2)
    (I IR:Plane) (hIR:IR=(ΓR*dR)⁻¹ • I)
    (hI:‖I‖≤C*Real.exp 64*H*(ΓD*dD^2*t+ΓD^2*t^2)) (Z:Plane) (hZ:‖Z‖=D):
    let γ:=ΓD/ΓR
    let r:=(dD^2/ΓD)/(dR^2/ΓR)
    let age:=t/(dR^2/ΓR)
    let P:=antiLinear (-2*Complex.I*star IR/(star Z)^3)
    0<γ^2/D^4 ∧ ‖P‖/(γ^2/D^4)≤1024*C*Real.exp 64*p^2*(r*age+age^2):=by
  dsimp only
  let Q:=((dD^2/ΓD)/(dR^2/ΓR))*(t/(dR^2/ΓR))+(t/(dR^2/ΓR))^2
  have hQ:0≤Q:=by dsimp only [Q];positivity
  have hNorm:‖antiLinear (-2*Complex.I*star IR/(star Z)^3)‖=2*‖IR‖/D^3:=by
    norm_num [norm_antiLinear,norm_div,norm_mul,norm_pow,norm_star,hZ]
  have hIRNorm:‖IR‖=(ΓR*dR)⁻¹*‖I‖:=by
    rw [hIR,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (mul_pos hΓR hdR)).le]
  have hExact:(2*((ΓR*dR)⁻¹*‖I‖)/D^3)/((ΓD/ΓR)^2/D^4)=
      (2*D/(ΓR*dR*(ΓD/ΓR)^2))*‖I‖:=by
    field_simp
  have hAlgebra:(2*D/(ΓR*dR*(ΓD/ΓR)^2))*
      (C*Real.exp 64*H*(ΓD*dD^2*t+ΓD^2*t^2))=
      2*C*Real.exp 64*((dR^2/ΓR)*R*H)*(D*dR/R)*Q:=by
    dsimp only [Q]
    field_simp
  have hRatio:D*dR/R≤2:=(div_le_iff₀ hR).mpr (by nlinarith only [hUpper])
  have hFactor:0≤2*C*Real.exp 64*((dR^2/ΓR)*R*H):=by positivity
  refine ⟨by positivity,?_⟩
  rw [hNorm,hIRNorm,hExact]
  calc
    _≤(2*D/(ΓR*dR*(ΓD/ΓR)^2))*(C*Real.exp 64*H*(ΓD*dD^2*t+ΓD^2*t^2)):=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _=2*C*Real.exp 64*((dR^2/ΓR)*R*H)*(D*dR/R)*Q:=hAlgebra
    _≤2*C*Real.exp 64*((dR^2/ΓR)*R*H)*2*Q:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio hFactor) hQ
    _=1024*C*Real.exp 64*p^2*Q:=by rw [hClock];ring

theorem current_dipole_at {T q L B δ Tplus Cgeometry K ta S:ℝ} {N k:ℕ}
    {hq0:1<q} (hT:0<T) (hT1:T≤1) (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64)
    (hSmall:136*Scales.h L^Scales.beta q<δ) (hta:0≤ta) (hS:0<S)
    (hnN:k+1≤N) (p:Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he:TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ sout:ℝ)
    (hSout:0≤sout)
    (hEnd:time ta (Scales.tau q L (k+1)) sout+Scales.tau q L (k+1)*S≤T):
    let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let Ω:=(e ψ).vorticity
    let te:=time ta (Scales.tau q L (k+1)) sout
    let c:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L (k+1)) (μ (k+1)) te
    let Z:=TransportedCanonicalReference.reference T Ω
    ∀(_hFull:FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ)
      (_hcarrier:∀t∈Icc (0:ℝ) T,∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t x=0),
      FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ ∧
      (∀t∈Icc te T,
        ‖c t-(Z t+(Scales.R L (k+1):Plane))‖≤
          (δ+136*Scales.h L^Scales.beta q*(t-te))*Scales.R L (k+1) ∧
        c t∈Metric.ball (Z t+(Scales.R L (k+1):Plane)) (2*δ*Scales.R L (k+1))) ∧
      ∀σ∈Icc (0:ℝ) S,∀X:Plane,
        X∈Metric.closedBall (Z (time te (Scales.tau q L (k+1)) σ)+(Scales.R L k:Plane))
          (2*δ*Scales.R L k)→
        let t:=time te (Scales.tau q L (k+1)) σ
        let dR:=Scales.d q L k
        let dD:=Scales.d q L (k+1)
        let ΓR:=Scales.Gamma q L k
        let ΓD:=Scales.Gamma q L (k+1)
        let γ:=ΓD/ΓR
        let νR:=fun i=>density dR 1 (μ (k+1) i t)
        let ω:=ClusterEnergy.vorticity (fun i=>ΓD*strength i) (fun i=>μ (k+1) i t)
        let ωR:=ClusterEnergy.vorticity (fun i=>γ*strength i) νR
        let I:=∫x:Plane,ω x • x
        let IR:=∫y:Plane,ωR y • y
        let b:=dR⁻¹ • c t
        let z:=dR⁻¹ • X-b
        let D:=‖z‖
        let ε:=γ^2/D^4
        let P:=antiLinear (-2*Complex.I*star IR/(star z)^3)
        (∀i,Integrable (fun x:Plane=>μ (k+1) i t x • x) volume ∧
          Integrable (fun y:Plane=>νR i y • y) volume ∧
          νR i=density (dD/dR)⁻¹ 1 (density dD 1 (μ (k+1) i t))) ∧
        Integrable (fun x:Plane=>ω x • x) volume ∧
        Integrable (fun y:Plane=>ωR y • y) volume ∧
        IR=(ΓR*dR)⁻¹ • I ∧
        D*dR=‖X-c t‖ ∧ 0<D ∧ Scales.R L k/2≤D*dR ∧ D*dR≤2*Scales.R L k ∧
        0<ε ∧ ‖P‖/ε≤1024*fullAgeConstant Cgeometry K*Real.exp 64*
          (Scales.positionRatio q L k)^2*
          (Scales.timeRatio q L k*(t/Scales.tau q L k)+(t/Scales.tau q L k)^2):=by
  dsimp only
  intro hFull hcarrier
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let Ω:=(e ψ).vorticity
  let te:=time ta (Scales.tau q L (k+1)) sout
  have hτD:0<Scales.tau q L (k+1):=Scales.tau_pos q L (k+1)
  have hte:0≤te:=add_nonneg hta (mul_nonneg hτD.le hSout)
  have hteT:te≤T:=(le_add_of_nonneg_right (mul_nonneg hτD.le hS.le)).trans hEnd
  obtain ⟨hFlow,hTr,hΩ1,hΩTop,hInit,hTags,hProps,hPad⟩:=
    TriggeredHierarchyFiniteTagDataC1.properties p v he ψ
  have hPartition:TriggeredHierarchyInitialData.initial q L B p v ψ=ᵐ[volume]
      HierarchyVelocitySplitting.density q L N strength μ0:=Eventually.of_forall (congrFun hInit)
  have h1 (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ0 j i) 1 volume:=(hProps j hj i).1
  have hTop (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ0 j i) ⊤ volume:=(hProps j hj i).2.1
  have hPos (j:ℕ) (hj:j≤N) (i:Fin 4):∀ᵐx∂(volume:Measure Plane),0≤μ0 j i x:=(hProps j hj i).2.2.1
  have hMass (j:ℕ) (hj:j≤N) (i:Fin 4):(∫x:Plane,μ0 j i x)=1:=(hProps j hj i).2.2.2.1
  have hTagsT (j:ℕ) (_hj:j≤N) (i:Fin 4):Flow.ExactTransportOn T (μ j i) (μ0 j i) (e ψ).flow:=
    (hTags j i).restrict hT1
  have hMuT (i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ (k+1) i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict
      (hProps (k+1) hnN i).2.2.2.2.2 hT1
  have hPole:=ActualReceiverDonorPoleDistanceHelper.bounds hT hT1 hq hL hScale hδ hδmax hSmall
    hnN ⟨hte,hteT⟩ (hFlow.restrict hT.le hT1) (hTr.restrict hT1) hΩ1 hΩTop μ μ0
    hTagsT hPartition h1 hTop hPos hMass (fun i=>(hProps (k+1) hnN i).2.2.2.2.1) hMuT hcarrier
  have hDynamics:=hFull.2.2.1.1
  have hCurrent:=hDynamics.2.2.2.2.2.1
  refine ⟨hFull,hPole.1,?_⟩
  intro σ hσ X hX
  let t:=time te (Scales.tau q L (k+1)) σ
  have ht: t∈Icc (0:ℝ) T:=⟨add_nonneg hte (mul_nonneg hτD.le hσ.1),
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hσ.2 hτD.le)).trans hEnd⟩
  have hte_t:te≤t:=le_add_of_nonneg_right (mul_nonneg hτD.le hσ.1)
  have hD:=hPole.2 t ⟨hte_t,ht.2⟩ X hX
  have hRows:=hCurrent t ht
  have hdR:0<Scales.d q L k:=Scales.d_pos q L k
  have hdD:0<Scales.d q L (k+1):=Scales.d_pos q L (k+1)
  have hΓR:0<Scales.Gamma q L k:=Scales.Gamma_pos q L k
  have hΓD:0<Scales.Gamma q L (k+1):=Scales.Gamma_pos q L (k+1)
  have hFirst:=receiver_first hdR hΓR (fun i=>μ (k+1) i t) hRows.2.1
  have hC:0≤fullAgeConstant Cgeometry K:=
    (by norm_num : (0:ℝ)≤7).trans ((le_max_right (14*K+12) 7).trans (le_max_right _ _))
  have hH:0≤256*Scales.h L^Scales.beta q*Scales.R L k^(Scales.nu q-3):=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤256)
      (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
      (Real.rpow_pos_of_pos (Scales.R_pos L k) _).le
  have hPay:=dipole_scalar hdR hΓR hdD hΓD (Scales.R_pos L k) hD.2.1 hH hC ht.1 hD.2.2.2
    (TriggeredFixedArcEntryImpulseHelper.receiver_donor_impulse_clock q L k)
    _ _ hFirst.2 (hFull.2.2.2 σ hσ) _ rfl
  refine ⟨?_,hRows.2.1,hFirst.1,hFirst.2,hD.1,hD.2.1,hD.2.2.1,hD.2.2.2,hPay.1,?_⟩
  · intro i
    have hChange:=SpatialDensityMoments.first_moment hdR (hRows.1 i).1
    refine ⟨(hRows.1 i).1,hChange.1,?_⟩
    exact ActualDonorReceiverMomentRescalingHelper.probability_density_comp
      (div_pos hdD hdR) hdR (by field_simp) _
  · exact hPay.2

end EulerLean.Patch.ActualCurrentImpulseDipolePaymentHelper
