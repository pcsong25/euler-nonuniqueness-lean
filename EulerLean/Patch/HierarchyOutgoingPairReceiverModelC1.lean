import EulerLean.Patch.MatchedTriggeredOutgoingImpulse
import EulerLean.Patch.HierarchyOutgoingPairTensorMomentC1
import EulerLean.Patch.ActualDonorReceiverMomentRescaling
import EulerLean.Patch.SelectedAdjacentSignedMomentC1
import EulerLean.Vortex.RemoteScaling

/-! Original-data outgoing tensor in adjacent receiver units.
The SAME donor origin tin is retained; this is not a receiver-entry,
quiet-frame or selected-phase identification. ONE original-data parent
retains its entire packet and witnesses before the new closed queries.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyOutgoingPairReceiverModelHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 SignedMoment
open HierarchyOutgoingPairImpulseRateC1 HierarchyOutgoingPairComplexMomentC1
open HierarchyOutgoingPairTensorMomentHelper ActualDonorReceiverMomentRescalingHelper
open ComplexMomentTensor
open scoped ENNReal Topology

/-- Actual outputs only; the donor's entire original tensor packet is first. -/
def ReceiverUnitModelData (T q L δ : ℝ) (nPrev : ℕ) (Ω : ℝ → Plane → ℝ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (tin K Cmom E v : ℝ)
    (u : ℝ → VortexState) (qrot : Circle) : Prop :=
  let n := nPrev+1
  let dD := Scales.d q L n
  let dR := Scales.d q L nPrev
  let tauD := Scales.tau q L n
  let tauR := Scales.tau q L nPrev
  let gamma := Scales.Gamma q L n/Scales.Gamma q L nPrev
  let sigma := dD/dR
  let r := Scales.timeRatio q L nPrev
  let sR := r*v
  let Md := HierarchyRemoteClockCapsC1.clockCap q L n
  let t := time tin tauD v
  let cext := CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin
  let bD := dD⁻¹ • cext t
  let bR := dR⁻¹ • cext t
  let nuD := fun i => SourceNormalizationExteriorC1.components tin tauD dD (μ n) i v
  let nuR := fun i => CanonicalSpatialRescaling.density dR 1 (μ n i t)
  let omegaD := ClusterEnergy.vorticity strength nuD
  let omegaR := ClusterEnergy.vorticity (fun i => gamma*strength i) nuR
  let cD := dD⁻¹ • (TransportedCanonicalReference.reference T Ω t+(Scales.R L n : Plane))
  let R0 := ‖cD‖+δ*Scales.R L n/dD
  let zD := SourceArcCenteredReference.reference qrot u v
  let M_D := ComplexMomentTensor.tensorMoment omegaD bD
  let M_R := ComplexMomentTensor.tensorMoment omegaR bR
  NormalizedExteriorTensorData T q L δ n Ω μ tin K Cmom E Md v u qrot ∧
  (    (∀ i, MemLp (nuD i) ⊤ volume) ∧
    (∀ i, ∀ᵐ y ∂(volume : Measure Plane),0 ≤ nuD i y) ∧
    (∀ i,(∫ y : Plane,nuD i y) = 1) ∧
    (∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall 0 R0 → nuD i y = 0) ∧
    (∀ i, MemLp (nuR i) 1 volume ∧ MemLp (nuR i) ⊤ volume ∧
      (∀ᵐ y ∂(volume : Measure Plane),0 ≤ nuR i y) ∧
      (∫ y : Plane,nuR i y) = 1 ∧
      (∀ᵐ y ∂(volume : Measure Plane),
        y ∉ Metric.closedBall 0 (sigma*R0) → nuR i y = 0) ∧
      Integrable (fun y : Plane => nuD i y • y) volume ∧
      Integrable (fun y : Plane => nuR i y • y) volume ∧
      center (nuR i) = sigma • center (nuD i)) ∧
    MemLp omegaD ⊤ volume ∧
    (∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall 0 R0 → omegaD y = 0) ∧
    Integrable (fun y : Plane => omegaD y • tensor (y-bD) (y-bD)) volume ∧
    Integrable (fun y : Plane => omegaR y • tensor (y-bR) (y-bR)) volume ∧
    Integrable (fun y : Plane => omegaD y • (y-bD)^2) volume ∧
    Integrable (fun y : Plane => omegaR y • (y-bR)^2) volume ∧
    Integrable (fun y : Plane => omegaD y • y) volume ∧
    Integrable (fun y : Plane => omegaR y • y) volume ∧
    MemLp omegaR ⊤ volume ∧
    (∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall 0 (sigma*R0) → omegaR y = 0) ∧
    tensorMoment omegaR bR = (gamma*sigma^2) • tensorMoment omegaD bD ∧
    (∫ y : Plane,omegaR y • (y-bR)^2) =
      (gamma*sigma^2) • (∫ y : Plane,omegaD y • (y-bD)^2) ∧
    (∫ y : Plane,omegaR y • y) =
      (gamma*sigma) • (∫ y : Plane,omegaD y • y)) ∧
  bR = sigma • bD ∧ t = time tin tauR sR ∧
  (∀ i,nuR i = CanonicalSpatialRescaling.density sigma⁻¹ 1 (nuD i)) ∧
  r = sigma^2/gamma ∧ gamma*sigma^2 = gamma^2*r ∧
  ∀ thetaD : ℝ,qrot = Circle.exp thetaD →
    (gamma*sigma^2) • secondMoment zD =
      gamma^2 • ReceiverCoefficient.actualMoment u r thetaD sR ∧
    ‖M_R-gamma^2 • ReceiverCoefficient.actualMoment u r thetaD sR‖/gamma^2 =
      r*‖M_D-secondMoment zD‖ ∧
    ‖M_R-gamma^2 • ReceiverCoefficient.actualMoment u r thetaD sR‖/gamma^2 ≤
      r*(Cmom*(E*(1+v)+Md*(v+v^2))) ∧
    ‖M_R-gamma^2 • ReceiverCoefficient.actualMoment u r thetaD sR‖/gamma^2 ≤
      Cmom*(E*(r+sR)+320*(Scales.tau q L nPrev*Scales.h L^Scales.beta q)*(r*sR+sR^2))

private theorem receiver_model_at {T q L δ tin K Cmom E v : ℝ} {nPrev : ℕ}
    {Ω : ℝ → Plane → ℝ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ}
    (u : ℝ → VortexState) (qrot : Circle)
    (hTensor : NormalizedExteriorTensorData T q L δ (nPrev+1) Ω μ tin K Cmom E
      (HierarchyRemoteClockCapsC1.clockCap q L (nPrev+1)) v u qrot)
    (hv : 0 ≤ v) (hCmom : 0 ≤ Cmom) :
    ReceiverUnitModelData T q L δ nPrev Ω μ tin K Cmom E v u qrot := by
  let n := nPrev+1
  let dD := Scales.d q L n
  let dR := Scales.d q L nPrev
  let tauD := Scales.tau q L n
  let tauR := Scales.tau q L nPrev
  let gamma := Scales.Gamma q L n/Scales.Gamma q L nPrev
  let sigma := dD/dR
  let r := Scales.timeRatio q L nPrev
  let sR := r*v
  let Md := HierarchyRemoteClockCapsC1.clockCap q L n
  let t := time tin tauD v
  let cext := CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin
  let bD := dD⁻¹ • cext t
  let bR := dR⁻¹ • cext t
  let nuD := fun i => SourceNormalizationExteriorC1.components tin tauD dD (μ n) i v
  let nuR := fun i => CanonicalSpatialRescaling.density dR 1 (μ n i t)
  let omegaD := ClusterEnergy.vorticity strength nuD
  let omegaR := ClusterEnergy.vorticity (fun i => gamma*strength i) nuR
  let cD := dD⁻¹ • (TransportedCanonicalReference.reference T Ω t+(Scales.R L n : Plane))
  let RR := δ*Scales.R L n/dD
  let R0 := ‖cD‖+RR
  let zD := SourceArcCenteredReference.reference qrot u v
  let M_D := ComplexMomentTensor.tensorMoment omegaD bD
  let M_R := ComplexMomentTensor.tensorMoment omegaR bR
  have hdD : 0 < dD := Scales.d_pos q L n
  have hdR : 0 < dR := Scales.d_pos q L nPrev
  have hGamma : 0 < gamma := div_pos (Scales.Gamma_pos q L n) (Scales.Gamma_pos q L nPrev)
  have hSigma : 0 < sigma := div_pos hdD hdR
  have hr : 0 < r := Scales.timeRatio_pos q L nPrev
  have hSize : dD = sigma*dR := by dsimp only [sigma];field_simp
  have hRatio : r = sigma^2/gamma := by
    dsimp only [r,Scales.timeRatio,Scales.tau,sigma,gamma,dD,dR,n]
    field_simp [(Scales.Gamma_pos q L nPrev).ne',(Scales.Gamma_pos q L (nPrev+1)).ne',
      (Scales.d_pos q L nPrev).ne']
  have hCoeff : gamma*sigma^2 = gamma^2*r := by
    rw [hRatio]
    field_simp
  have hOrigin : bR = sigma • bD := by
    dsimp only [bR,bD,sigma]
    rw [smul_smul]
    congr 1
    field_simp
  have hTimeCoeff : tauR*r = tauD := by
    dsimp only [tauR,tauD,r,Scales.timeRatio,n]
    field_simp [(Scales.tau_pos q L nPrev).ne']
  have hTime : t = time tin tauR sR := by
    change tin+tauD*v = tin+tauR*(r*v)
    rw [←mul_assoc,hTimeCoeff]
  have hProbability (i : Fin 4) := hTensor.1 i
  have hCarrier (i : Fin 4) : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall 0 R0 → nuD i x = 0 := by
    have hh : ∀ᵐ x ∂(volume : Measure Plane),x ∉ Metric.closedBall cD RR → nuD i x = 0 :=
      (hProbability i).2.2.2.2
    filter_upwards [hh] with x hx
    intro hout
    apply hx
    intro hin
    apply hout
    rw [Metric.mem_closedBall,dist_eq_norm,sub_zero]
    have hhx : ‖x-cD‖ ≤ RR := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hin
    have htri : ‖x‖ ≤ ‖x-cD‖+‖cD‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x-cD) cD
    exact htri.trans ((add_le_add hhx le_rfl).trans_eq (by dsimp only [R0];ring))
  have hNuR (i : Fin 4) : nuR i = CanonicalSpatialRescaling.density sigma⁻¹ 1 (nuD i) :=
    probability_density_comp hSigma hdR hSize (μ n i t)
  have hNuRAll : nuR = fun i => CanonicalSpatialRescaling.density sigma⁻¹ 1 (nuD i) := funext hNuR
  have hRescale := four_tag_rescale hSigma hGamma (fun i => (hProbability i).2.1)
    (fun i => (hProbability i).2.2.1) (fun i => (hProbability i).2.2.2.1) hCarrier bD
  have hScaleRaw := hRescale.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hScale : M_R = (gamma*sigma^2) • M_D := by
    dsimp only [M_R,M_D,omegaR,omegaD]
    rw [hNuRAll,hOrigin]
    exact hScaleRaw
  have hDonor : ‖M_D-secondMoment zD‖ ≤ Cmom*(E*(1+v)+Md*(v+v^2)) :=
    hTensor.2.2.2.2.2
  refine ⟨hTensor,?_,hOrigin,hTime,hNuR,hRatio,hCoeff,?_⟩
  · change (    (∀ i, MemLp (nuD i) ⊤ volume) ∧
    (∀ i, ∀ᵐ y ∂(volume : Measure Plane),0 ≤ nuD i y) ∧
    (∀ i,(∫ y : Plane,nuD i y) = 1) ∧
    (∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall 0 R0 → nuD i y = 0) ∧
    (∀ i, MemLp (nuR i) 1 volume ∧ MemLp (nuR i) ⊤ volume ∧
      (∀ᵐ y ∂(volume : Measure Plane),0 ≤ nuR i y) ∧
      (∫ y : Plane,nuR i y) = 1 ∧
      (∀ᵐ y ∂(volume : Measure Plane),
        y ∉ Metric.closedBall 0 (sigma*R0) → nuR i y = 0) ∧
      Integrable (fun y : Plane => nuD i y • y) volume ∧
      Integrable (fun y : Plane => nuR i y • y) volume ∧
      center (nuR i) = sigma • center (nuD i)) ∧
    MemLp omegaD ⊤ volume ∧
    (∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall 0 R0 → omegaD y = 0) ∧
    Integrable (fun y : Plane => omegaD y • tensor (y-bD) (y-bD)) volume ∧
    Integrable (fun y : Plane => omegaR y • tensor (y-bR) (y-bR)) volume ∧
    Integrable (fun y : Plane => omegaD y • (y-bD)^2) volume ∧
    Integrable (fun y : Plane => omegaR y • (y-bR)^2) volume ∧
    Integrable (fun y : Plane => omegaD y • y) volume ∧
    Integrable (fun y : Plane => omegaR y • y) volume ∧
    MemLp omegaR ⊤ volume ∧
    (∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall 0 (sigma*R0) → omegaR y = 0) ∧
    tensorMoment omegaR bR = (gamma*sigma^2) • tensorMoment omegaD bD ∧
    (∫ y : Plane,omegaR y • (y-bR)^2) =
      (gamma*sigma^2) • (∫ y : Plane,omegaD y • (y-bD)^2) ∧
    (∫ y : Plane,omegaR y • y) =
      (gamma*sigma) • (∫ y : Plane,omegaD y • y))
    dsimp only [omegaR,omegaD]
    rw [hNuRAll,hOrigin]
    exact hRescale
  · intro thetaD hAngle
    have hClock : sR/(sigma^2/gamma) = v := by
      rw [←hRatio]
      dsimp only [sR]
      exact mul_div_cancel_left₀ v hr.ne'
    have hModel : (gamma*sigma^2) • secondMoment zD =
        gamma^2 • ReceiverCoefficient.actualMoment u r thetaD sR := by
      have hh := ReceiverCoefficient.physical_actualMoment u sigma gamma thetaD sR hGamma.ne'
      rw [hClock,←hAngle,secondMoment_smul,smul_smul,←hRatio] at hh
      exact hh
    have hDiff : M_R-gamma^2 • ReceiverCoefficient.actualMoment u r thetaD sR =
        (gamma*sigma^2) • (M_D-secondMoment zD) := by
      rw [hScale,←hModel,smul_sub]
    have hNorm : ‖M_R-gamma^2 • ReceiverCoefficient.actualMoment u r thetaD sR‖/gamma^2 =
        r*‖M_D-secondMoment zD‖ := by
      rw [hDiff,norm_smul,Real.norm_of_nonneg (mul_nonneg hGamma.le (sq_nonneg sigma)),hCoeff]
      field_simp
    have hRaw : ‖M_R-gamma^2 • ReceiverCoefficient.actualMoment u r thetaD sR‖/gamma^2 ≤
        r*(Cmom*(E*(1+v)+Md*(v+v^2))) := by
      rw [hNorm]
      exact mul_le_mul_of_nonneg_left hDonor hr.le
    have hPayment := SelectedAdjacentSignedMomentHelper.hierarchy_receiver_clock_payment q L nPrev (E := E)
      hv (show sR = Scales.timeRatio q L nPrev*v from rfl) hCmom
    exact ⟨hModel,hNorm,hRaw,hRaw.trans hPayment.2.2⟩

theorem exists_constants {rn ap Cinit : ℝ} (hrn : 0<rn) (hap : 0<ap)
    (hapmax : ap≤1/2) (hrnmax : rn≤ap/64) (hCinit : 0≤Cinit) :
    ∃ Rpair>0, Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃ δPair>0, δPair≤1 ∧ ∃ ηPair>0, ηPair<1 ∧ ηPair<Rpair ∧ ∃ Cpair≥1,
      ∀ (K c:ℝ),16≤K→0<c→c≤1/4→∃Cstar≥1,
      let Cmom:=(6*K+10)*Cstar+2*Cpair
      ∀ {T q L δ s ellCenter ell02 ell13 S:ℝ} {n N:ℕ}
    (_hT:0<T) (_hT1:T≤1) (_hq:3≤q) (_hL:Real.log 8≤L)
    (_hScale:Real.log 2≤3*Scales.alpha q*L) (_hδ:0<δ) (_hδmax:δ≤1/64) (_hSmall:136*Scales.h L^Scales.beta q<δ)
    (_hmargin:3*(Scales.d q L n*rn)+s<ellCenter)
    (_hnN:n≤N) (_hrmax:3*(Scales.d q L n*rn)≤δ*Scales.R L n)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (_hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (_hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1:MemLp Ω₀ 1 volume) (_hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (_htr:∀k≤N,∀j,Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (_hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N Vortex.ConfigurationField.strength μ₀)
    (_h1:∀k≤N,∀j,MemLp (μ₀ k j) 1 volume)
    (_hTop:∀k≤N,∀j,MemLp (μ₀ k j) ⊤ volume)
    (_hpos:∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),0≤μ₀ k j y)
    (_hmass:∀k≤N,∀j,(∫y:Plane,μ₀ k j y)=1)
    (_hCS:∀k≤N,∀j,HasCompactSupport (μ₀ k j))
    (_hμ:∀k≤N,∀j,AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (_hcarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j t y=0)
    (_hPoint:∀t∈Ioo (0:ℝ) T,
      c*Scales.d q L n≤‖centroid (μ n 0) t-centroid (μ n 2) t‖ ∧
      c*Scales.d q L n≤‖centroid (μ n 1) t-centroid (μ n 3) t‖)
    (_hPatch02:∀t∈Ioo (0:ℝ) T,∀i∈({0,2}:Finset (Fin 4)),∀j∈({1,3}:Finset (Fin 4)),
      ∀ᵐy∂(volume:Measure Plane),μ n j t y≠0→c*Scales.d q L n≤‖centroid (μ n i) t-y‖)
    (_hPatch13:∀t∈Ioo (0:ℝ) T,∀i∈({1,3}:Finset (Fin 4)),∀j∈({0,2}:Finset (Fin 4)),
      ∀ᵐy∂(volume:Measure Plane),μ n j t y≠0→c*Scales.d q L n≤‖centroid (μ n i) t-y‖)
    (_hSameRemote:∀t∈Ioo (0:ℝ) T,∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐy∂(volume:Measure Plane),μ k l t y≠0→∀j∈Finset.univ.erase l,
        ∀ᵐz∂(volume:Measure Plane),μ k j t z≠0→c*Scales.d q L k≤‖y-z‖)
    (_hlocal:∀t∈Icc (0:ℝ) T,∀j:Fin 4,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n j) t) s→μ n j t y=0)
    (_hsep:∀t∈Icc (0:ℝ) T,∀i∈({0,2}:Finset (Fin 4)),∀j∈({1,3}:Finset (Fin 4)),
      ellCenter≤‖centroid (μ n i) t-centroid (μ n j) t‖)
    (tin:ℝ) (_htin:0≤tin) (_hS:0<S) (_hEnd:tin+Scales.tau q L n*S≤T)
    (_hell02:0<ell02) (_hell13:0<ell13)
    (_hPair02:∀t∈Icc (0:ℝ) T,ell02≤‖centroid (μ n 0) t-centroid (μ n 2) t‖)
    (_hPair13:∀t∈Icc (0:ℝ) T,ell13≤‖centroid (μ n 1) t-centroid (μ n 3) t‖)
    (_hMargin:2*Scales.d q L n≤δ*Scales.R L n)
    (b₀:Fin 4→Plane)
    (_hDisk:∀i,μ₀ n i=ᵐ[volume]fun x=>DiskDensity.density (Scales.a q L n) (x-b₀ i))
    (_hEntry:∀i:Fin 4,variance (μ n i tin)+(Scales.d q L n)^2*
      deficit (Scales.a q L n) (μ n i tin)≤Cinit*(Scales.a q L n)^2)
    (_hEntry24:∀i:Fin 4,(∫x:Plane,μ n i tin x*‖x-centroid (μ n i) tin‖^24)≤
      Cinit*(Scales.d q L n)^24*(Scales.eta q L n*(1+tin/Scales.tau q L n))^8)
    (_hEntrySupport:∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centroid (μ n i) tin)
        (Scales.d q L n*(Cinit*SupportScale.polynomialRadius (Scales.eta q L n) (tin/Scales.tau q L n)))→
      μ n i tin x=0)
    (_hEta:Scales.eta q L n<ηPair)
    (_hCost:Scales.OutgoingPairConcentrationCostSmall.cost q L ap c K≤δPair)
    {a:ℝ} (_ha:a<0) (u:ℝ→VortexState)
    (_hu:∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)
    (_hA₀:Intrinsic.A (u 0).1 (u 0).2=1) (_hV₀:ActualSaddle.V (u 0).1 (u 0).2=0)
    (_hU₀:0<ActualSaddle.U (u 0).1 (u 0).2) (_hC₀:0<Intrinsic.C (u 0).1 (u 0).2)
    (_hR₀:Intrinsic.R (u 0).1 (u 0).2=8*K^2)
    (_hDir:OutgoingAsymptotics.outDirection u=1) (qrot:Circle)
    (E:ℝ) (_hEtaE:(Scales.eta q L n)^2≤E) (_hEmax:E≤1)
    (_hGrowthSmall:Cstar*(E+HierarchyRemoteClockCapsC1.clockCap q L n*S)≤1/8),
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let η:=Scales.eta q L n
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    let Md:=HierarchyRemoteClockCapsC1.clockCap q L n
    let y:=fun s i=>TransportMoment.centroid (ν i) s
    let c_:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin
    let z:=SourceArcCenteredReference.reference qrot u
    let δd₁:=fun s=>GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (z s)
    let δd₂:=fun s=>GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (z s)
    let δm₁:=fun s=>GeneralPairs.m₁ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₁ (z s)
    let δm₂:=fun s=>GeneralPairs.m₂ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₂ (z s)
    let Ev:=fun s=>‖δd₁ s‖+‖δd₂ s‖
    let Em:=fun s=>‖δm₁ s‖+‖δm₂ s‖
    Ev 0≤E→Em 0≤E→
    ∃(P02potential:ℝ×Plane→ℝ) (B02:Set Plane) (P13potential:ℝ×Plane→ℝ) (B13:Set Plane),
      ((GivenNeutralPairMomentSupportC1.Properties (3*rn/4) Rpair Cpair η S (tin/τ)
        (fun i=>ν (SourceNormReindex.firstPairEquiv i)) un P02potential B02 ∧
      GivenNeutralPairMomentSupportC1.Properties (3*rn/4) Rpair Cpair η S (tin/τ)
        (fun i=>ν (SourceNormReindex.secondPairEquiv i)) un P13potential B13 ∧
      HierarchyAllFourNeutralPairsMomentSupportC1.AllFourBounds d τ tin Rpair Cpair η S (tin/τ) (μ n) ν ∧
    0<Md ∧ Md*S≤1 ∧
    (∀s∈Icc (0:ℝ) S,∀i,
      Integrable (fun x:Plane=>μ n i (time tin τ s) x • x) volume ∧
      Integrable (fun x:Plane=>ν i s x • x) volume ∧
      y s i=d⁻¹ • TransportMoment.centroid (μ n i) (time tin τ s)) ∧
    (∀f∈({δd₁,δd₂,δm₁,δm₂}:Set (ℝ→Plane)),
      AbsolutelyContinuousOnInterval f 0 S ∧
      ∀s∈Ioo (0:ℝ) S,HasDerivAt f (deriv f s) s) ∧
    AbsolutelyContinuousOnInterval Ev 0 S ∧ AbsolutelyContinuousOnInterval Em 0 S ∧
    (∀s:ℝ,0≤Ev s ∧ 0≤Em s) ∧
    (∀s∈Icc (0:ℝ) S,
      Ev s≤Cstar*(E+Md*s) ∧ Em s≤Cstar*(E*(1+s)+Md*(s+s^2))) ∧
    (∀σ∈Icc (0:ℝ) S,
      ‖GeneralPairs.q (y σ)-GeneralPairs.q (z σ)‖≤Cstar*(E+Md*S)*(K+σ) ∧
      (ap<‖GeneralPairs.d₁ (y σ)‖ ∧ ‖GeneralPairs.d₁ (y σ)‖<2) ∧
      (ap<‖GeneralPairs.d₂ (y σ)‖ ∧ ‖GeneralPairs.d₂ (y σ)‖<2) ∧
      3*(K+σ)/8≤‖GeneralPairs.q (y σ)‖ ∧ ‖GeneralPairs.q (y σ)‖<7*(K+σ) ∧
      (K+σ)/4<‖GeneralPairs.q (y σ)‖) ∧
    (∀nPrev:ℕ,n=nPrev+1→∀σ∈Icc (0:ℝ) S,
      time tin τ σ∈Ioo (0:ℝ) T→ImpulseRateData q L N nPrev μ tin K σ) ∧
    ∀σ∈Icc (0:ℝ) S,StaticComplexMomentData q L n μ tin K σ) ∧
    (∀σ∈Icc (0:ℝ) S,NormalizedExteriorTensorData T q L δ n Ω μ tin K Cmom E Md σ u qrot)) ∧
    ∀nPrev:ℕ,n=nPrev+1→∀v∈Icc (0:ℝ) S,
      ReceiverUnitModelData T q L δ nPrev Ω μ tin K Cmom E v u qrot :=by
  obtain ⟨Rpair,hR,hRr,hRl,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,hFactory⟩:=
    HierarchyOutgoingPairTensorMomentHelper.exists_constants hrn hap hapmax hrnmax hCinit
  refine ⟨Rpair,hR,hRr,hRl,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,?_⟩
  intro K c hK hc hcQuarter
  obtain ⟨Cstar,hCstar,hGiven⟩:=hFactory K c hK hc hcQuarter
  refine ⟨Cstar,hCstar,?_⟩
  dsimp only
  intro T q L δ s ellCenter ell02 ell13 S n N hT hT1 hq hL hScale hδ hδmax hSmall
    hmargin hnN hrmax Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
    hcarrier hPoint hPatch02 hPatch13 hSameRemote hlocal hsep tin htin hS hEnd hell02 hell13 hPair02 hPair13
    hMargin b₀ hDisk hEntry hEntry24 hEntrySupport hEta hCost
    a ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot E hEtaE hEmax hGrowthSmall hEv0 hEm0
  obtain ⟨P02,B02,P13,B13,hOld⟩:=
    hGiven hT hT1 hq hL hScale hδ hδmax hSmall hmargin hnN hrmax hflow hΩtr hΩ1 hΩTop μ μ₀
      htr hInit h1 hTop hpos hmass hCS hμ hcarrier hPoint hPatch02 hPatch13 hSameRemote hlocal hsep
      tin htin hS hEnd hell02 hell13 hPair02 hPair13 hMargin b₀ hDisk hEntry hEntry24 hEntrySupport
      hEta hCost ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot E hEtaE hEmax hGrowthSmall hEv0 hEm0
  refine ⟨P02,B02,P13,B13,hOld,?_⟩
  intro nPrev hn v hv
  subst n
  have hCmom : 0 ≤ (6*K+10)*Cstar+2*Cpair := by positivity
  exact receiver_model_at u qrot (hOld.2 v hv) hv.1 hCmom

end EulerLean.Patch.HierarchyOutgoingPairReceiverModelHelper

namespace EulerLean.Patch.HierarchyOutgoingPairReceiverModelHelper
open Set MeasureTheory Euler Vortex ConfigurationField CorrectedEnergyStatic SourceNormalizationJetsC1
open HierarchyOutgoingPairTensorMomentHelper
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

/-- Equation (5.8) for the actual adjacent donor on the measured outgoing
stage. Its four transported tags and the section rotation are fixed over
the entire interval, including its endpoints. -/
theorem model_on_matched_stage {q L B T δ tin S rn ap Rpair Cpair Cgrow K E a C₀ : ℝ}
    {N k : ℕ} {hq₀ : 1 < q} (hnN : k+1 ≤ N) (hT1 : T ≤ 1)
    (htin : 0 ≤ tin) (hEnd : tin+Scales.tau q L (k+1)*S ≤ T)
    (hK : 16 ≤ K) (hCg : 1 ≤ Cgrow) (hCp : 0 ≤ Cpair)
    (hEta : (Scales.eta q L (k+1))^2 ≤ E) (ha : a < 0) (u : ℝ → VortexState)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    (p : Parameters q L B N)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ : ℝ) (rot : Circle) :
    let n := k+1
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let Z := TransportedCanonicalReference.reference T Ω
    let Cmom := (6*K+10)*Cgrow+2*Cpair
    MatchedTriggeredOutgoingImpulse.OutgoingStageData q L T tin S rn ap Rpair Cpair Cgrow K E N n Ω μ u rot →
    (∀ t ∈ Icc (0:ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n) → μ n i t x=0) →
    ∀ v ∈ Icc (0:ℝ) S, ReceiverUnitModelData T q L δ k Ω μ tin K Cmom E v u rot := by
  dsimp only
  intro hStage hMacro v hv
  let n := k+1
  let Ω := (e ψ).vorticity
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let t := time tin τ v
  let b := d⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin t
  have hd : 0 < d := Scales.d_pos q L n
  have hτ : 0 < τ := Scales.tau_pos q L n
  have ht : t ∈ Icc (0:ℝ) T := ⟨add_nonneg htin (mul_nonneg hτ.le hv.1),
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 hτ.le)).trans hEnd⟩
  obtain ⟨hFlow,_,_,_,_,hTags,hProps,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hNow (i : Fin 4) := IntervalClusterEnergy.transported_patch_properties (by norm_num : (0:ℝ)<1)
    hFlow (hTags n i) (hProps n hnN i).1 (hProps n hnN i).2.1 (hProps n hnN i).2.2.1
    (hProps n hnN i).2.2.2.1 (t:=t) ⟨ht.1,ht.2.trans hT1⟩
  have hProb (i : Fin 4) := SourceProbabilityMoments.probability hd (hNow i).1 (hNow i).2.1
    (hNow i).2.2.1 (hNow i).2.2.2 (hMacro t ht i)
  obtain ⟨_,_,_,_,_,_,hAll,hMd,_,_,_,_,_,_,hGrowth,hGeom,_⟩ := hStage
  have hPairs := hGeom v hv
  have hTensor := SelectedAdjacentTensorMomentHelper.adjacent_tensor_at hAll hv hK hCg hCp hMd.le hEta
    (fun i => (hProb i).2.1) (fun i => (hProb i).2.2.1) (fun i => (hProb i).2.2.2.1)
    (fun i => (hProb i).2.2.2.2) b 1 u ha hSource.1 hSource.2.1 hSource.2.2.1 hSource.2.2.2.1
    hSource.2.2.2.2.1 hSource.2.2.2.2.2.1 rot hPairs.2.1.2.le hPairs.2.2.1.2.le
    (hGrowth v hv).1 (hGrowth v hv).2
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hC0 : 0 ≤ Cgrow := zero_le_one.trans hCg
  apply receiver_model_at u rot _ hv.1 (by positivity)
  refine ⟨hProb,hTensor.2.1,?_,?_,?_,?_⟩
  · simpa only [one_mul,one_smul,abs_one] using hTensor.2.2.1
  · simpa only [one_mul,one_smul,abs_one] using hTensor.2.2.2.1
  · simpa only [one_mul,one_smul,abs_one] using hTensor.2.2.2.2.1
  · simpa only [one_mul,one_smul,abs_one] using hTensor.2.2.2.2.2.1

end EulerLean.Patch.HierarchyOutgoingPairReceiverModelHelper
