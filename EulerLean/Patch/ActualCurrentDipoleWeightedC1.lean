import EulerLean.Patch.ActualCurrentImpulseDipolePaymentC1
import EulerLean.Foundation.FullAgeQuadraticWeightedCost
import EulerLean.Scales.HierarchyNeutralTailClock

/-!
# PRIVATE actual current-dipole cost with the original exponential weight

Printed44 and58,(5.22). The actual impulse/exterior trajectory are at
full original physical age. Their regularity is derived before quotient
integrability and integration; receiver prefixes include zero duration.
The given FullAge packet and honest stopped macro/observer guards remain
explicit. No nominal pole, fixed epsilon, phase or selected-stage claim.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualCurrentDipoleWeightedHelper
open Set Filter MeasureTheory Euler TransportMoment CorrectedEnergyStatic
open Vortex ConfigurationField KernelGradient CanonicalSpatialRescaling
open TriggeredOutgoingFullAgeImpulseHelper SourceNormalizationJetsC1
open QuietHierarchyEulerParameterFamily (Parameters)
open CurrentWeightedDifferenceIntegral
open scoped ENNReal Topology

def receiverImpulse (q L:ℝ) (k:ℕ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (t:ℝ):Plane:=
  ∫y:Plane,ClusterEnergy.vorticity
    (fun i=>(Scales.Gamma q L (k+1)/Scales.Gamma q L k)*strength i)
    (fun i=>density (Scales.d q L k) 1 (μ (k+1) i t)) y • y

def quotient (T q L:ℝ) (k:ℕ) (Ω:ℝ→Plane→ℝ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (te:ℝ) (X:ℝ→Plane) (s:ℝ):ℝ:=
  let t:=time te (Scales.tau q L k) s
  let c:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L (k+1)) (μ (k+1)) te
  let z:=(Scales.d q L k)⁻¹ • X s-(Scales.d q L k)⁻¹ • c t
  let γ:=Scales.Gamma q L (k+1)/Scales.Gamma q L k
  ‖antiLinear (-2*Complex.I*star (receiverImpulse q L k μ t)/(star z)^3)‖/(γ^2/‖z‖^4)

theorem weighted_current_dipole {lambda:ℝ} (hlambda:0<lambda):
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
      ∀(_hFull:FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ)
        (_hcarrier:∀t∈Icc (0:ℝ) T,∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
          x∉Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t x=0)
        (X:ℝ→Plane) (_hXC:ContinuousOn X (Icc (0:ℝ) U))
        (_hX:∀s∈Icc (0:ℝ) U,X s∈Metric.closedBall
          (Z (time te (Scales.tau q L k) s)+(Scales.R L k:Plane)) (2*δ*Scales.R L k))
        (a:ℝ→ℝ) (_hA:Integrable a ((volume:Measure ℝ).restrict (Icc 0 U)))
        (_hLower:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 U)),lambda/2≤a s),
        let J:=quotient T q L k Ω μ te X
        FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ ∧
        ContinuousOn J (Icc (0:ℝ) U) ∧
        Integrable J ((volume:Measure ℝ).restrict (Icc 0 U)) ∧
        Integrable (fun s=>weight a s*J s) ((volume:Measure ℝ).restrict (Icc 0 U)) ∧
        (∫s in 0..U,weight a s*J s)≤
          (1024*fullAgeConstant Cgeometry K*Real.exp 64*C)*
          (Scales.positionRatio q L k)^2*(1+te/Scales.tau q L k)^2:=by
  obtain ⟨C,hC,hCost⟩:=FullAgeQuadraticWeightedCostHelper.bounds hlambda
  refine ⟨C,hC,?_⟩
  intro T q L B δ Tplus Cgeometry K ta S U N k hq0 hT hT1 hq hL hScale hδ hδmax hSmall
    hta hS hnN p v e he ψ sout hSout hEnd hU hUS
  dsimp only
  intro hFull hcarrier X hXC hX a hA hLower
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let Ω:=(e ψ).vorticity
  let te:=time ta (Scales.tau q L (k+1)) sout
  let τR:=Scales.tau q L k
  let τD:=Scales.tau q L (k+1)
  let r:=Scales.timeRatio q L k
  let s0:=te/τR
  let f:=fun s:ℝ=>time te τR s
  let c:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L (k+1)) (μ (k+1)) te
  let I:=centroid (ClusterVarianceDynamics.clusterVorticity
    (fun i=>Scales.Gamma q L (k+1)*strength i) (μ (k+1)))
  let IR:=fun s:ℝ=>receiverImpulse q L k μ (f s)
  let z:=fun s:ℝ=>(Scales.d q L k)⁻¹ • X s-(Scales.d q L k)⁻¹ • c (f s)
  let D:=fun s:ℝ=>‖z s‖
  let γ:=Scales.Gamma q L (k+1)/Scales.Gamma q L k
  let J:=quotient T q L k Ω μ te X
  let A:=1024*fullAgeConstant Cgeometry K*Real.exp 64*(Scales.positionRatio q L k)^2
  have hτR:0<τR:=Scales.tau_pos q L k
  have hτD:0<τD:=Scales.tau_pos q L (k+1)
  have hr:0<r:=Scales.timeRatio_pos q L k
  have hr1:r≤1:=(div_le_one hτR).mpr
    (Scales.HierarchyNeutralTailClock.tau_le hq (Scales.L_pos_of_log_eight_le hL).le (Nat.le_succ k))
  have hte:0≤te:=add_nonneg hta (mul_nonneg hτD.le hSout)
  have hteT:te≤T:=(le_add_of_nonneg_right (mul_nonneg hτD.le hS.le)).trans hEnd
  have hs0:0≤s0:=div_nonneg hte hτR.le
  have hClock (s:ℝ):time te τD (s/r)=f s:=by
    dsimp only [time,f,r,Scales.timeRatio,τD,τR]
    field_simp [(Scales.tau_pos q L (k+1)).ne',(Scales.tau_pos q L k).ne']
  have hNative (s:ℝ) (hs:s∈Icc (0:ℝ) U):s/r∈Icc (0:ℝ) S:=
    ⟨div_nonneg hs.1 hr.le,(div_le_iff₀ hr).mpr (by simpa only [mul_comm] using hs.2.trans hUS)⟩
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) U):f s∈Icc (0:ℝ) T:=by
    rw [←hClock s]
    exact ⟨add_nonneg hte (mul_nonneg hτD.le (hNative s hs).1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hNative s hs).2 hτD.le)).trans hEnd⟩
  have hAge (s:ℝ):f s/τR=s0+s:=by
    dsimp only [f,time,s0]
    field_simp
  have hPoint:=ActualCurrentImpulseDipolePaymentHelper.current_dipole_at hT hT1 hq hL hScale
    hδ hδmax hSmall hta hS hnN p v he ψ sout hSout hEnd hFull hcarrier
  have hAt (s:ℝ) (hs:s∈Icc (0:ℝ) U):
      IR s=(Scales.Gamma q L k*Scales.d q L k)⁻¹ • I (f s) ∧ 0<D s ∧
      J s≤A*(r*(s0+s)+(s0+s)^2):=by
    have hx:=hX s hs
    change X s∈Metric.closedBall
      (TransportedCanonicalReference.reference T Ω (f s)+(Scales.R L k:Plane))
      (2*δ*Scales.R L k) at hx
    rw [←hClock s] at hx
    have hh:=hPoint.2.2 (s/r) (hNative s hs) (X s) hx
    dsimp only at hh
    rw [hClock s] at hh
    obtain ⟨_,_,_,hIR,_,hD,_,_,_,hPay⟩:=hh
    refine ⟨hIR,hD,?_⟩
    change J s≤A*(r*(f s/τR)+(f s/τR)^2) at hPay
    simpa only [hAge s] using hPay
  obtain ⟨hFlow,hTr,hΩ1,hΩTop,hInit,hTags,hProps,hPad⟩:=
    TriggeredHierarchyFiniteTagDataC1.properties p v he ψ
  have hMuT (i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ (k+1) i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict
      (hProps (k+1) hnN i).2.2.2.2.2 hT1
  have hExterior:=CanonicalClusterExteriorReferenceC1.source_data hT
    (hFlow.restrict hT.le hT1) (hTr.restrict hT1) hΩ1 hΩTop
    (Scales.Gamma q L (k+1)) (μ (k+1)) (μ0 (k+1))
    (fun i=>(hTags (k+1) i).restrict hT1)
    (fun i=>(hProps (k+1) hnN i).1) (fun i=>(hProps (k+1) hnN i).2.1)
    (fun i=>(hProps (k+1) hnN i).2.2.2.2.1) hMuT ⟨hte,hteT⟩
  have hc:ContinuousOn c (Icc (0:ℝ) T):=hExterior.2.2.2.2.2.2.1
  have hIC:ContinuousOn I (Icc (0:ℝ) T):=
    hFull.2.2.1.1.2.1.continuousOn.mono Icc_subset_uIcc
  have hf:ContinuousOn f (Icc (0:ℝ) U):=by dsimp only [f,time];fun_prop
  have hIRC:ContinuousOn IR (Icc (0:ℝ) U):=
    ((hIC.comp hf hTime).const_smul ((Scales.Gamma q L k*Scales.d q L k)⁻¹)).congr
      (fun s hs=>(hAt s hs).1)
  have hDC:ContinuousOn D (Icc (0:ℝ) U):=
    ((hXC.const_smul ((Scales.d q L k)⁻¹)).sub
      ((hc.comp hf hTime).const_smul ((Scales.d q L k)⁻¹))).norm
  have hγ:0<γ:=div_pos (Scales.Gamma_pos q L (k+1)) (Scales.Gamma_pos q L k)
  have hQuot (s:ℝ) (hs:s∈Icc (0:ℝ) U):J s=2*‖IR s‖*D s/γ^2:=by
    have hn:‖antiLinear (-2*Complex.I*star (IR s)/(star (z s))^3)‖=2*‖IR s‖/(D s)^3:=by
      norm_num [norm_antiLinear,norm_div,norm_mul,norm_pow,norm_star,D]
    change ‖antiLinear (-2*Complex.I*star (IR s)/(star (z s))^3)‖/(γ^2/(D s)^4)=_
    rw [hn]
    field_simp [(hAt s hs).2.1.ne',hγ.ne']
  have hJC:ContinuousOn J (Icc (0:ℝ) U):=
    (((hIRC.norm.const_mul 2).mul hDC).div_const (γ^2)).congr hQuot
  have hJI:Integrable J ((volume:Measure ℝ).restrict (Icc 0 U)):=
    hJC.integrableOn_compact isCompact_Icc
  have hCostAt:=hCost hU hs0 hr.le hr1 a hA hLower
  have hActualI:Integrable (fun s=>weight a s*J s) ((volume:Measure ℝ).restrict (Icc 0 U)):=
    (hCostAt.1.mul hJC).integrableOn_compact isCompact_Icc
  have hCfull:0≤fullAgeConstant Cgeometry K:=
    (by norm_num : (0:ℝ)≤7).trans ((le_max_right (14*K+12) 7).trans (le_max_right _ _))
  have hA0:0≤A:=by dsimp only [A];positivity
  have hMajor (s:ℝ) (hs:s∈Icc (0:ℝ) U):
      weight a s*J s≤A*(weight a s*(r*(s0+s)+(s0+s)^2)):=by
    have hw:0≤weight a s:=(Real.exp_pos _).le
    have hh:=mul_le_mul_of_nonneg_left (hAt s hs).2.2 hw
    nlinarith only [hh]
  have hActualInt:IntervalIntegrable (fun s=>weight a s*J s) volume 0 U:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hActualI
  have hMajorInt:IntervalIntegrable (fun s=>A*(weight a s*(r*(s0+s)+(s0+s)^2))) volume 0 U:=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hCostAt.2.2.1).const_mul A
  refine ⟨hFull,hJC,hJI,hActualI,?_⟩
  calc
    _≤∫s in 0..U,A*(weight a s*(r*(s0+s)+(s0+s)^2)):=
      intervalIntegral.integral_mono_on hU hActualInt hMajorInt hMajor
    _=A*(∫s in 0..U,weight a s*(r*(s0+s)+(s0+s)^2)):=
      intervalIntegral.integral_const_mul _ _
    _≤A*(C*(1+s0)^2):=mul_le_mul_of_nonneg_left hCostAt.2.2.2 hA0
    _=(1024*fullAgeConstant Cgeometry K*Real.exp 64*C)*
        (Scales.positionRatio q L k)^2*(1+te/Scales.tau q L k)^2:=by
      dsimp only [A,s0,τR]
      ring

end EulerLean.Patch.ActualCurrentDipoleWeightedHelper
