import EulerLean.Patch.TriggeredHierarchyTopInitializationUniformC1
import EulerLean.Patch.SelectedAdjacentTensorMomentC1
import EulerLean.Patch.ActualDonorReceiverMomentRescaling
import EulerLean.Vortex.RemoteScaling

/-! SAME old top initializer, actual tensor and receiver model.
The old constants, orbit, family, phase and positive prefix are retained.
A genuine finite carrier comes from the already proved centered carriers;
no macro reconstruction, extra stage, factory, threshold or clock reset.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyTopTensorModelHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 SignedMoment ComplexMomentTensor
open TriggeredHierarchyTopInitializationUniformC1 ActualDonorReceiverMomentRescalingHelper
open QuietHierarchyEulerParameterFamily (Parameters)
open TriggeredHierarchyInitialData
open scoped ENNReal Topology

/-- Literal actual closed-time tensor outputs, with the old comparison first. -/
def NativeTopTensorData (T q L rn ap Rpair Cpair Cstar K Cmom : ℝ) (N : ℕ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (Ω : ℝ → Plane → ℝ)
    (u : ℝ → VortexState) (ψ v : ℝ) : Prop :=
  let d := Scales.d q L N
  let τ := Scales.tau q L N
  let η := Scales.eta q L N
  let ν := SourceNormalizationExteriorC1.components 0 τ d (μ N)
  let t := time 0 τ v
  let b := d⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L N) (μ N) 0 t
  let y := fun i => center (ν i v)
  let R0 := (∑ i : Fin 4, ‖y i‖)+Rpair/2
  let z := SourceArcCenteredReference.reference (Circle.exp ψ) u v
  let ω := ClusterEnergy.vorticity strength (fun i => ν i v)
  let M := tensorMoment ω b
  let P := tensor (GeneralPairs.m₁ y-b) (GeneralPairs.d₁ y)+
    tensor (GeneralPairs.d₁ y) (GeneralPairs.m₁ y-b)+
    tensor (GeneralPairs.m₂ y-b) (GeneralPairs.d₂ y)+
    tensor (GeneralPairs.d₂ y) (GeneralPairs.m₂ y-b)
  let C := fun i => ∫ x : Plane,ν i v x • tensor (x-y i) (x-y i)
  let Ev := ‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖+‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖
  let Em := ‖GeneralPairs.m₁ y-b-GeneralPairs.m₁ z‖+‖GeneralPairs.m₂ y-b-GeneralPairs.m₂ z‖
  TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K T N μ Ω u (Circle.exp ψ) ∧
  (∀ i,Integrable (fun x : Plane => μ N i t x • x) volume ∧
    Integrable (fun x : Plane => ν i v x • x) volume ∧
    y i=d⁻¹ •center (μ N i t)) ∧
  (∀ i,MemLp (μ N i t) 1 volume ∧ MemLp (μ N i t) ⊤ volume ∧
    (∀ᵐ x ∂(volume : Measure Plane),0≤μ N i t x) ∧ (∫ x : Plane,μ N i t x)=1 ∧
    ∀ᵐ x ∂(volume : Measure Plane),x∉Metric.closedBall (center (μ N i t)) (d*(Rpair/2))→μ N i t x=0) ∧
  (∀ i,MemLp (ν i v) 1 volume ∧ MemLp (ν i v) ⊤ volume ∧
    (∀ᵐ x ∂(volume : Measure Plane),0≤ν i v x) ∧ (∫ x : Plane,ν i v x)=1 ∧
    ∀ᵐ x ∂(volume : Measure Plane),x∉Metric.closedBall (y i) (Rpair/2)→ν i v x=0) ∧
  (∀ i,∀ᵐ x ∂(volume : Measure Plane),x∉Metric.closedBall 0 R0→ν i v x=0) ∧
  (∀ i,Integrable (fun x : Plane => ν i v x • tensor (x-b) (x-b)) volume ∧
    Integrable (fun x : Plane => ν i v x • tensor (x-y i) (x-y i)) volume ∧
    Integrable (fun x : Plane => ν i v x*‖x-y i‖^2) volume ∧ ‖C i‖≤variance (ν i v)) ∧
  Integrable (fun x : Plane => ω x • tensor (x-b) (x-b)) volume ∧
  M=P+((C 0-C 2)+(C 1-C 3)) ∧
  ‖M-secondMoment z‖≤(∑ i : Fin 4,variance (ν i v))+4*Em+6*(K+v)*Ev ∧
  ‖M-secondMoment z‖≤Cmom*(η^2*(1+v)+HierarchyRemoteClockCapsC1.clockCap q L N*(v+v^2))

private theorem native_tensor_at {q L B rn ap Rpair Cpair Cstar K T v a C₀ : ℝ}
    {N : ℕ} {hq : 1<q} (p : Parameters q L B N) (u : ℝ → VortexState)
    {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ : ℝ)
    (ha : a<0) (hSource : SelectedSourceData K a C₀ u)
    (hK : 16≤K) (hCstar : 1≤Cstar) (hCpair : 0≤Cpair) (hT1 : T≤1)
    (hComp : TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K T N
      (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ) (e ψ).vorticity u (Circle.exp ψ))
    (hv : v∈Icc (0 : ℝ) (T/Scales.tau q L N)) :
    NativeTopTensorData T q L rn ap Rpair Cpair Cstar K ((6*K+10)*Cstar+2*Cpair) N
      (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ) (e ψ).vorticity u ψ v := by
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let d := Scales.d q L N
  let τ := Scales.tau q L N
  let η := Scales.eta q L N
  let ν := SourceNormalizationExteriorC1.components 0 τ d (μ N)
  let t := time 0 τ v
  let y := fun i => center (ν i v)
  let R0 := (∑ i : Fin 4,‖y i‖)+Rpair/2
  let b := d⁻¹ • CanonicalClusterExteriorReferenceC1.reference T (e ψ).vorticity (Scales.Gamma q L N) (μ N) 0 t
  have hd : 0<d := Scales.d_pos q L N
  have hτ : 0<τ := Scales.tau_pos q L N
  have hKeep := hComp
  obtain ⟨P02,B02,P13,B13,hP02,hP13,hAll,hMd,hMdS,hMom,hJets,hEvAC,hEmAC,hNonneg,hGrowth,hGeom,hRate,hStage,hGrouped⟩ := hComp
  have hFirst := hMom v hv
  have ht : t∈Icc (0 : ℝ) T := by
    constructor
    · exact add_nonneg le_rfl (mul_nonneg hτ.le hv.1)
    · change 0+τ*v≤T
      rw [zero_add]
      exact (mul_le_mul_of_nonneg_left hv.2 hτ.le).trans_eq (mul_div_cancel₀ T hτ.ne')
  have htOriginal : t∈Icc (0 : ℝ) 1 := ⟨ht.1,ht.2.trans hT1⟩
  have hHalfN (i : Fin 4) : ∀ᵐ x ∂(volume : Measure Plane),
      x∉Metric.closedBall (y i) (Rpair/2)→ν i v x=0 :=
    ((hAll v hv).2 i).2.2.2.2.2.1
  have hHalfP (i : Fin 4) : ∀ᵐ x ∂(volume : Measure Plane),
      x∉Metric.closedBall (center (μ N i t)) (d*(Rpair/2))→μ N i t x=0 :=
    ((hAll v hv).2 i).2.2.2.2.2.2
  obtain ⟨hflow,hΩtr,hΩ1,hΩTop,hPart,htr,hTag,hBeyond⟩ :=
    TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hNow1 (i : Fin 4) : MemLp (μ N i t) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr N i) (hTag N le_rfl i).1 t htOriginal).1
  have hNowTop (i : Fin 4) : MemLp (μ N i t) ⊤ volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr N i) (hTag N le_rfl i).2.1 t htOriginal).1
  have hProb (i : Fin 4) := ActiveTransportTransfer.properties_of_original_transport
    (hflow.inverse_at t htOriginal) (htr N i t htOriginal)
    (memLp_one_iff_integrable.mp (hTag N le_rfl i).1) (hTag N le_rfl i).2.2.1
  have hMass (i : Fin 4) : (∫ x : Plane,μ N i t x)=1 := (hProb i).2.2.trans (hTag N le_rfl i).2.2.2.1
  have hNorm (i : Fin 4) := SourceProbabilityMoments.probability hd (hNow1 i) (hNowTop i)
    (hProb i).2.1 (hMass i) (hHalfP i)
  have hCarrier (i : Fin 4) : ∀ᵐ x ∂(volume : Measure Plane),x∉Metric.closedBall 0 R0→ν i v x=0 := by
    filter_upwards [hHalfN i] with x hx
    intro hout
    apply hx
    intro hin
    apply hout
    rw [Metric.mem_closedBall,dist_eq_norm,sub_zero]
    have hh : ‖x-y i‖≤Rpair/2 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hin
    have hi : ‖y i‖≤∑ j : Fin 4,‖y j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (y j)) (Finset.mem_univ i)
    have htri : ‖x‖≤‖x-y i‖+‖y i‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x-y i) (y i)
    exact htri.trans ((add_le_add hh hi).trans_eq (by dsimp only [R0];ring))
  have hTensor := SelectedAdjacentTensorMomentHelper.adjacent_tensor_at hAll hv hK hCstar hCpair
    hMd.le (le_rfl : η^2≤η^2) (fun i => (hNorm i).2.1) (fun i => (hNorm i).2.2.1)
    (fun i => (hNorm i).2.2.2.1) hCarrier b 1 u ha hSource.1
    hSource.2.1 hSource.2.2.1 hSource.2.2.2.1 hSource.2.2.2.2.1 hSource.2.2.2.2.2.1
    (Circle.exp ψ) (hGeom v hv).2.1.2.le (hGeom v hv).2.2.1.2.le
    (hGrowth v hv).1 (hGrowth v hv).2
  refine ⟨hKeep,hFirst,fun i => ⟨hNow1 i,hNowTop i,(hProb i).2.1,hMass i,hHalfP i⟩,
    fun i => ⟨(hNorm i).1,(hNorm i).2.1,(hNorm i).2.2.1,(hNorm i).2.2.2.1,hHalfN i⟩,
    hCarrier,?_,?_,?_,?_,?_⟩
  · intro i
    exact (hTensor.2.1 i).2
  · simpa only [one_mul,one_smul,abs_one,ComplexMomentTensor.tensorMoment] using hTensor.2.2.1
  · simpa only [one_mul,one_smul,abs_one,ComplexMomentTensor.tensorMoment] using hTensor.2.2.2.1
  · simpa only [one_mul,one_smul,abs_one,ComplexMomentTensor.tensorMoment] using hTensor.2.2.2.2.1
  · simpa only [one_mul,one_smul,abs_one,ComplexMomentTensor.tensorMoment] using hTensor.2.2.2.2.2.1

/-- Actual receiver-unit outputs at the SAME old physical-zero top prefix. -/
def ReceiverTopModelData (T q L rn ap Rpair Cpair Cstar K Cmom : ℝ)
    (nPrev : ℕ) (Ω : ℝ → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (u : ℝ → VortexState) (ψ v : ℝ) : Prop :=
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
  let t := time 0 tauD v
  let cext := CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) 0
  let bD := dD⁻¹ • cext t
  let bR := dR⁻¹ • cext t
  let nuD := fun i => SourceNormalizationExteriorC1.components 0 tauD dD (μ n) i v
  let nuR := fun i => CanonicalSpatialRescaling.density dR 1 (μ n i t)
  let omegaD := ClusterEnergy.vorticity strength nuD
  let omegaR := ClusterEnergy.vorticity (fun i => gamma*strength i) nuR
  let yD := fun i => center (nuD i)
  let R0 := (∑ i : Fin 4,‖yD i‖)+Rpair/2
  let zD := SourceArcCenteredReference.reference (Circle.exp ψ) u v
  let M_D := ComplexMomentTensor.tensorMoment omegaD bD
  let M_R := ComplexMomentTensor.tensorMoment omegaR bR
  NativeTopTensorData T q L rn ap Rpair Cpair Cstar K Cmom n μ Ω u ψ v ∧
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
  bR = sigma • bD ∧ t = time 0 tauR sR ∧
  (∀ i,nuR i = CanonicalSpatialRescaling.density sigma⁻¹ 1 (nuD i)) ∧
  r = sigma^2/gamma ∧ gamma*sigma^2 = gamma^2*r ∧
    (gamma*sigma^2) • secondMoment zD =
      gamma^2 • ReceiverCoefficient.actualMoment u r ψ sR ∧
    ‖M_R-gamma^2 • ReceiverCoefficient.actualMoment u r ψ sR‖/gamma^2 =
      r*‖M_D-secondMoment zD‖ ∧
    ‖M_R-gamma^2 • ReceiverCoefficient.actualMoment u r ψ sR‖/gamma^2 ≤
      r*(Cmom*(((Scales.eta q L n)^2)*(1+v)+Md*(v+v^2))) ∧
    ‖M_R-gamma^2 • ReceiverCoefficient.actualMoment u r ψ sR‖/gamma^2 ≤
      Cmom*(((Scales.eta q L n)^2)*(r+sR)+320*(Scales.tau q L nPrev*Scales.h L^Scales.beta q)*(r*sR+sR^2))

private theorem receiver_top_model_at {T q L rn ap Rpair Cpair Cstar K Cmom v : ℝ}
    {nPrev : ℕ} {Ω : ℝ → Plane → ℝ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ}
    (u : ℝ → VortexState) (ψ : ℝ)
    (hNative : NativeTopTensorData T q L rn ap Rpair Cpair Cstar K Cmom (nPrev+1) μ Ω u ψ v)
    (hv : 0≤v) (hCmom : 0≤Cmom) :
    ReceiverTopModelData T q L rn ap Rpair Cpair Cstar K Cmom nPrev Ω μ u ψ v := by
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
  let t := time 0 tauD v
  let cext := CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) 0
  let bD := dD⁻¹ • cext t
  let bR := dR⁻¹ • cext t
  let nuD := fun i => SourceNormalizationExteriorC1.components 0 tauD dD (μ n) i v
  let nuR := fun i => CanonicalSpatialRescaling.density dR 1 (μ n i t)
  let omegaD := ClusterEnergy.vorticity strength nuD
  let omegaR := ClusterEnergy.vorticity (fun i => gamma*strength i) nuR
  let yD := fun i => center (nuD i)
  let R0 := (∑ i : Fin 4,‖yD i‖)+Rpair/2
  let zD := SourceArcCenteredReference.reference (Circle.exp ψ) u v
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
  have hTime : t = time 0 tauR sR := by
    change 0+tauD*v = 0+tauR*(r*v)
    rw [←mul_assoc,hTimeCoeff]
  have hProbability (i : Fin 4) := hNative.2.2.2.1 i
  have hCarrier (i : Fin 4) : ∀ᵐ x ∂(volume : Measure Plane),
      x∉Metric.closedBall 0 R0→nuD i x=0 := hNative.2.2.2.2.1 i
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
  have hDonor : ‖M_D-secondMoment zD‖ ≤ Cmom*(((Scales.eta q L n)^2)*(1+v)+Md*(v+v^2)) :=
    hNative.2.2.2.2.2.2.2.2.2
  refine ⟨hNative,?_,hOrigin,hTime,hNuR,hRatio,hCoeff,?_⟩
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
  · have hClock : sR/(sigma^2/gamma) = v := by
      rw [←hRatio]
      dsimp only [sR]
      exact mul_div_cancel_left₀ v hr.ne'
    have hModel : (gamma*sigma^2) • secondMoment zD =
        gamma^2 • ReceiverCoefficient.actualMoment u r ψ sR := by
      have hh := ReceiverCoefficient.physical_actualMoment u sigma gamma ψ sR hGamma.ne'
      rw [hClock,secondMoment_smul,smul_smul,←hRatio] at hh
      exact hh
    have hDiff : M_R-gamma^2 • ReceiverCoefficient.actualMoment u r ψ sR =
        (gamma*sigma^2) • (M_D-secondMoment zD) := by
      rw [hScale,←hModel,smul_sub]
    have hNorm : ‖M_R-gamma^2 • ReceiverCoefficient.actualMoment u r ψ sR‖/gamma^2 =
        r*‖M_D-secondMoment zD‖ := by
      rw [hDiff,norm_smul,Real.norm_of_nonneg (mul_nonneg hGamma.le (sq_nonneg sigma)),hCoeff]
      field_simp
    have hRaw : ‖M_R-gamma^2 • ReceiverCoefficient.actualMoment u r ψ sR‖/gamma^2 ≤
        r*(Cmom*(((Scales.eta q L n)^2)*(1+v)+Md*(v+v^2))) := by
      rw [hNorm]
      exact mul_le_mul_of_nonneg_left hDonor hr.le
    have hPayment := SelectedAdjacentSignedMomentHelper.hierarchy_receiver_clock_payment q L nPrev (E := (Scales.eta q L n)^2)
      hv (show sR = Scales.timeRatio q L nPrev*v from rfl) hCmom
    exact ⟨hModel,hNorm,hRaw,hRaw.trans hPayment.2.2⟩

/-- EACH SAME old psi/T witness retains its entire old payload before the new rows. -/
def TopTensorModelCapability (q L B rn ap Rpair Cpair Cstar K Cmom : ℝ) (N : ℕ)
    (p : Parameters q L B N) (u : ℝ → VortexState) {hq₁ : 1<q}
    (e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)) : Prop :=
  ∀ ψ : ℝ,
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let ω := ClusterEnergy.vorticity (fun i => Scales.Gamma q L N*strength i) (fun i => μ N i 0)
    ∃ T : ℝ, (0 < T ∧ T ≤ 1 ∧ 0 < T/Scales.tau q L N ∧
      (∀ t∈Icc (0 : ℝ) T,
        TransportedCanonicalReference.reference T Ω t=TransportedCanonicalReference.reference 1 Ω t ∧
        CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L N) (μ N) 0 t=
          CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) (μ N) 0 t) ∧
      Integrable (fun x : Plane => ω x • x) volume ∧ (∫ x : Plane, ω x • x)=0 ∧
      TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K T N μ Ω u (Circle.exp ψ)) ∧
      (∀ v∈Icc (0 : ℝ) (T/Scales.tau q L N),
        NativeTopTensorData T q L rn ap Rpair Cpair Cstar K Cmom N μ Ω u ψ v) ∧
      ∀ nPrev : ℕ,N=nPrev+1→∀ v∈Icc (0 : ℝ) (T/Scales.tau q L N),
        ReceiverTopModelData T q L rn ap Rpair Cpair Cstar K Cmom nPrev Ω μ u ψ v

theorem exists_constants {q rn ap δ : ℝ} (hq : 3 ≤ q) (hrn : 0 < rn) (hap : 0 < ap)
    (hapmax : ap ≤ 1/2) (hrnmax : rn ≤ ap/64) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (B Lbase : ℝ) :
    ∃ Rpair > 0, Rpair < 3*rn/4 ∧ Rpair ≤ (ap/2)/32 ∧
      ∃ δPair > 0, δPair ≤ 1 ∧ ∃ ηPair > 0, ηPair < 1 ∧ ηPair < Rpair ∧ ∃ Cpair ≥ 1,
      ∃ K : ℝ, 16 ≤ K ∧ ∃ a < 0, ∃ u : ℝ → VortexState, ∃ C₀ > 0,
        SelectedSourceData K a C₀ u ∧ ∃ Cstar ≥ 1,
        let Cmom := (6*K+10)*Cstar+2*Cpair
        ∃ L₀ : ℝ, Lbase ≤ L₀ ∧ 0 ≤ L₀ ∧
        ∀ L : ℝ, L₀ ≤ L →
          (Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*Scales.alpha q*L ∧
          (∀ n : ℕ, B*Scales.ReferenceBox.width q L n < 1/16) ∧
          (∀ n : ℕ, 0 < Scales.eta q L n ∧ Scales.eta q L n < ηPair ∧
            Scales.eta q L n < rn ∧ Scales.eta q L n < 1) ∧
          (∀ n : ℕ, Scales.a q L n + max 2 ‖centralState (u 0).1 (u 0).2‖*Scales.d q L n ≤ δ*Scales.R L n/2) ∧
          136*Scales.h L^Scales.beta q < δ ∧
          Scales.OutgoingPairConcentrationCostSmall.cost q L ap (ap/2) K < δPair ∧
          ∀ n : ℕ, Cstar*((Scales.eta q L n)^2+320*Scales.h L^Scales.beta q) ≤ 1/8) ∧
          ∀ (N : ℕ) (p : Parameters q L B N),
            ∃ e : ∀ ψ : ℝ, LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
                (initial q L B p (u 0) ψ),
              TopInitializationData q L B rn ap Rpair Cpair Cstar K N p u
                (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) e ∧
              TopTensorModelCapability q L B rn ap Rpair Cpair Cstar K Cmom N p u
                (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) e := by
  obtain ⟨Rpair,hRpair,hRrn,hRap,δPair,hδPair,hδPair1,ηPair,hηPair,hηPair1,hηRpair,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,L₀,hL₀,hL₀0,hLater⟩ :=
    TriggeredHierarchyTopInitializationUniformC1.exists_constants hq hrn hap hapmax hrnmax hδ hδmax B Lbase
  refine ⟨Rpair,hRpair,hRrn,hRap,δPair,hδPair,hδPair1,ηPair,hηPair,hηPair1,hηRpair,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,L₀,hL₀,hL₀0,?_⟩
  intro L hL
  obtain ⟨hNum,hFamilies⟩ := hLater L hL
  refine ⟨hNum,?_⟩
  intro N p
  obtain ⟨e,hTop⟩ := hFamilies N p
  refine ⟨e,hTop,?_⟩
  intro ψ
  dsimp only
  have he := hTop.2.1
  obtain ⟨T,hT,hT1,hS,hRefs,hImpulseI,hImpulse0,hComp⟩ := hTop.2.2.2.2.2.2.2 ψ
  refine ⟨T,⟨hT,hT1,hS,hRefs,hImpulseI,hImpulse0,hComp⟩,?_,?_⟩
  · intro v hv
    exact native_tensor_at p u he ψ ha hSelected hK hCstar (zero_le_one.trans hCpair) hT1 hComp hv
  · intro nPrev hN v hv
    subst N
    have hNative := native_tensor_at p u he ψ ha hSelected hK hCstar (zero_le_one.trans hCpair) hT1 hComp hv
    have hCmom : 0≤(6*K+10)*Cstar+2*Cpair := by positivity
    exact receiver_top_model_at u ψ hNative hv.1 hCmom

end EulerLean.Patch.TriggeredHierarchyTopTensorModelHelper
