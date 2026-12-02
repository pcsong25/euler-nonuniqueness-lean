import EulerLean.Patch.MatchedTriggeredOutgoingImpulse
import EulerLean.Patch.ActualCurrentImpulseDipolePaymentC1
import EulerLean.Patch.ComplexMomentTensorCenterChange
import EulerLean.Vortex.ActualExteriorMeanDisplacement
import EulerLean.Patch.SourceProbabilityMoments

/-!
# Moving the signed second moment to the donor mean

Page 44. Neutrality leaves a correction determined by the current signed
impulse. The two midpoint errors control the displacement from the exterior
trajectory to the true unsigned mean on the same outgoing stage.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MatchedOutgoingMomentOrigin
open Set Filter MeasureTheory Euler TransportMoment CorrectedEnergyStatic
open Vortex ConfigurationField GeneralPairs SignedMoment RemoteGradient KernelGradient
open ComplexMomentTensor SourceNormalizationJetsC1 CanonicalSpatialRescaling
open TriggeredOutgoingFullAgeImpulseHelper
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

local instance : NormedAddCommGroup (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedSpace

/-- Exact change of the full operator-valued second moment of a neutral
density. The raw first moment survives both linear cross terms. -/
theorem neutral_tensor_shift {ω : Plane → ℝ} (h1 : Integrable ω volume)
    (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall 0 R → ω x = 0)
    (hmass : (∫ x : Plane, ω x) = 0) (b c : Plane) :
    let I := ∫ x : Plane, ω x • x
    Integrable (fun x : Plane => ω x • x) volume ∧
    Integrable (fun x : Plane => ω x • tensor (x-b) (x-b)) volume ∧
    Integrable (fun x : Plane => ω x • tensor (x-c) (x-c)) volume ∧
    tensorMoment ω c - tensorMoment ω b = -(tensor (c-b) I + tensor I (c-b)) ∧
    ‖tensorMoment ω c - tensorMoment ω b‖ ≤ 2*‖c-b‖*‖I‖ := by
  dsimp only
  let I := ∫ x : Plane, ω x • x
  let Δ := c-b
  have hFirst : Integrable (fun x : Plane => ω x • x) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs continuous_id.continuousOn
  have hFb : Integrable (fun x : Plane => ω x • (x-b)) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs (continuous_id.sub continuous_const).continuousOn
  have hcenter : (∫ x : Plane, ω x • (x-b)) = I := by
    simp only [smul_sub,integral_sub hFirst (h1.smul_const b),integral_smul_const,hmass,zero_smul,sub_zero,I]
  have hB := (ComplexMomentTensor.data hTop hs b).1
  have hC := (ComplexMomentTensor.data hTop hs c).1
  let l : Plane →L[ℝ] (Plane →L[ℝ] Plane) := (InnerProductSpace.rankOne ℝ).flip Δ
  let r : Plane →L[ℝ] (Plane →L[ℝ] Plane) := (InnerProductSpace.rankOne ℝ) Δ
  have hL : Integrable (fun x : Plane => ω x • tensor (x-b) Δ) volume := by
    simpa only [l,tensor,map_smul,ContinuousLinearMap.flip_apply] using l.integrable_comp hFb
  have hR : Integrable (fun x : Plane => ω x • tensor Δ (x-b)) volume := by
    simpa only [r,tensor,map_smul] using r.integrable_comp hFb
  have hLI : (∫ x : Plane, ω x • tensor (x-b) Δ) = tensor I Δ := by
    have hh := l.integral_comp_comm hFb
    rw [hcenter] at hh
    simpa only [l,tensor,map_smul,ContinuousLinearMap.flip_apply] using hh
  have hRI : (∫ x : Plane, ω x • tensor Δ (x-b)) = tensor Δ I := by
    have hh := r.integral_comp_comm hFb
    rw [hcenter] at hh
    simpa only [r,tensor,map_smul] using hh
  have hNew : tensorMoment ω c = tensorMoment ω b - tensor I Δ - tensor Δ I := by
    unfold tensorMoment
    calc
      _ = ∫ x : Plane, (ω x • tensor (x-b) (x-b) - ω x • tensor (x-b) Δ -
          ω x • tensor Δ (x-b) + ω x • tensor Δ Δ) := by
        apply integral_congr_ae
        filter_upwards [] with x
        have hxc : x-c = (x-b)-Δ := by dsimp [Δ];abel
        rw [hxc]
        simp only [tensor_sub_left,tensor_sub_right,smul_sub]
        abel
      _ = _ := by
        have hd₁ := integral_sub hB hL
        have hd₂ := integral_sub (hB.sub hL) hR
        have hsum := integral_add ((hB.sub hL).sub hR) (h1.smul_const (tensor Δ Δ))
        simp only [Pi.sub_apply] at hd₁ hd₂ hsum
        rw [hsum,hd₂,hd₁,hLI,hRI,integral_smul_const,hmass,zero_smul,add_zero]
  have he : tensorMoment ω c-tensorMoment ω b = -(tensor Δ I+tensor I Δ) := by rw [hNew];abel
  refine ⟨hFirst,hB,hC,he,?_⟩
  rw [he,norm_neg]
  exact (norm_add_le _ _).trans_eq (by rw [norm_tensor,norm_tensor];ring)

private theorem displacement_at {T q L tin S rn ap Rpair Cpair Cgrow K E a C₀ : ℝ}
    {k N : ℕ} {Ω : ℝ → Plane → ℝ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ}
    {u : ℝ → VortexState} (r : Circle) (ha : a < 0)
    (hsource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    (hCg : 0 ≤ Cgrow) (hE : E ≤ 1)
    (hStage : MatchedTriggeredOutgoingImpulse.OutgoingStageData q L T tin S rn ap Rpair Cpair Cgrow K E N (k+1) Ω μ u r)
    (v : ℝ) (hv : v ∈ Icc (0:ℝ) S) :
    let n := k+1
    let dR := Scales.d q L k
    let t := time tin (Scales.tau q L n) v
    let b := CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin t
    let m := SourceRigidResidual.mean (fun i => center (μ n i t))
    let σ := Scales.sigma q L k
    let γ := Scales.Gamma q L n/Scales.Gamma q L k
    let s := Scales.timeRatio q L k*v
    ‖dR⁻¹ • m-dR⁻¹ • b‖ ≤ Cgrow*(σ+(γ/σ)*s) := by
  let n := k+1
  let d := Scales.d q L n
  let dR := Scales.d q L k
  let t := time tin (Scales.tau q L n) v
  let ν := SourceNormalizationExteriorC1.components tin (Scales.tau q L n) d (μ n)
  let y := fun i => TransportMoment.centroid (ν i) v
  let b := CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin t
  let m := SourceRigidResidual.mean (fun i => center (μ n i t))
  let σ := Scales.sigma q L k
  let γ := Scales.Gamma q L n/Scales.Gamma q L k
  let Md := HierarchyRemoteClockCapsC1.clockCap q L n
  have hd : 0 < d := Scales.d_pos q L n
  have hσ : 0 < σ := div_pos hd (Scales.d_pos q L k)
  obtain ⟨_,_,_,_,_,_,_,hMd,hMDS,hMom,_,_,_,_,hGrowth,_,_⟩ := hStage
  have hcent i : y i = d⁻¹ • center (μ n i t) := (hMom v hv i).2.2
  have hmean : SourceRigidResidual.mean y = d⁻¹ • m := by
    simp only [m,SourceRigidResidual.mean,Vortex.centroid,hcent,Complex.real_smul]
    ring
  have hscale : σ*d⁻¹ = dR⁻¹ := by change (d/dR)*d⁻¹ = dR⁻¹;field_simp
  have heq : dR⁻¹ • m-dR⁻¹ • b = σ • (SourceRigidResidual.mean y-d⁻¹ • b) := by
    rw [hmean,smul_sub,smul_smul,smul_smul,hscale]
  have hOrbit := hsource.1 v (ha.trans_le hv.1)
  have hmeanError := (ActualExteriorMeanDisplacement.reference_mean_displacement y (d⁻¹ • b)
    r hOrbit.2 hOrbit.1).2.2.1
  have hsmall : E+Md*v ≤ 2 :=
    (add_le_add hE ((mul_le_mul_of_nonneg_left hv.2 hMd.le).trans hMDS)).trans_eq (by norm_num)
  have hg : Cgrow*(E*(1+v)+Md*(v+v^2)) ≤ 2*(Cgrow*(1+v)) := by
    calc
      _ = (Cgrow*(1+v))*(E+Md*v) := by ring
      _ ≤ (Cgrow*(1+v))*2 := mul_le_mul_of_nonneg_left hsmall (mul_nonneg hCg (by linarith only [hv.1]))
      _ = _ := mul_comm _ _
  have hbnd : ‖SourceRigidResidual.mean y-d⁻¹ • b‖ ≤ Cgrow*(1+v) :=
    hmeanError.trans ((div_le_iff₀ (by norm_num : 0 < (2:ℝ))).mpr (by
      exact ((hGrowth v hv).2.trans hg).trans_eq (mul_comm _ _)))
  have hratio : Scales.timeRatio q L k = σ^2/γ := by
    dsimp only [Scales.timeRatio,Scales.tau,σ,Scales.sigma,γ,n]
    field_simp [(Scales.Gamma_pos q L k).ne',(Scales.Gamma_pos q L (k+1)).ne',
      (Scales.d_pos q L k).ne',(Scales.d_pos q L (k+1)).ne']
  change ‖dR⁻¹ • m-dR⁻¹ • b‖ ≤ Cgrow*(σ+(γ/σ)*(Scales.timeRatio q L k*v))
  have hγ : 0 < γ := div_pos (Scales.Gamma_pos q L n) (Scales.Gamma_pos q L k)
  rw [heq,norm_smul,Real.norm_of_nonneg hσ.le,hratio]
  exact (mul_le_mul_of_nonneg_left hbnd hσ.le).trans_eq (by field_simp)

private theorem origin_cost {ω : Plane → ℝ} (h1 : Integrable ω volume) (hTop : MemLp ω ⊤ volume)
    {R : ℝ} (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall 0 R → ω x = 0)
    (hmass : (∫ x : Plane, ω x) = 0) (b c z : Plane) {γ A B : ℝ} (hγ : 0 < γ) (hz : 0 < ‖z‖)
    (hdis : ‖c-b‖ ≤ A)
    (hPay : ‖antiLinear (-2*Complex.I*star (∫ x : Plane, ω x • x)/(star z)^3)‖/(γ^2/‖z‖^4) ≤ B) :
    let I := ∫ x : Plane, ω x • x
    let M := tensorMoment ω c - tensorMoment ω b
    let Q := thirdContraction z (tensorMoment ω c) - thirdContraction z (tensorMoment ω b)
    Integrable (fun x : Plane => ω x • tensor (x-b) (x-b)) volume ∧
    Integrable (fun x : Plane => ω x • tensor (x-c) (x-c)) volume ∧
    M = -(tensor (c-b) I + tensor I (c-b)) ∧ ‖M‖/γ^2 ≤ A/‖z‖*B ∧
    Q = antiLinear (6*Complex.I*star (c-b)*star I/(star z)^4) ∧
    ‖Q‖/(γ^2/‖z‖^4) ≤ 3*(A/‖z‖)*B := by
  obtain ⟨_,hb,hc,hM,hMnorm⟩ := neutral_tensor_shift h1 hTop hs hmass b c
  have hQ := ComplexMomentTensorCenterChange.contraction_shift h1 hTop hs hmass b c (norm_pos_iff.mp hz)
  have hQnorm := ComplexMomentTensorCenterChange.contraction_shift_norm h1 hTop hs hmass b c (norm_pos_iff.mp hz)
  let I := ∫ x : Plane, ω x • x
  have hP : ‖antiLinear (-2*Complex.I*star I/(star z)^3)‖ = 2*‖I‖/‖z‖^3 := by
    norm_num [norm_antiLinear,norm_div,norm_mul,norm_pow,norm_star]
  change ‖antiLinear (-2*Complex.I*star I/(star z)^3)‖/(γ^2/‖z‖^4) ≤ B at hPay
  rw [hP] at hPay
  have hp : 2*‖z‖*‖I‖/γ^2 ≤ B := by
    convert hPay using 1
    field_simp
  have hprod : (‖c-b‖/‖z‖)*(2*‖z‖*‖I‖/γ^2) ≤ (A/‖z‖)*B :=
    mul_le_mul (div_le_div_of_nonneg_right hdis hz.le) hp (by positivity)
      (div_nonneg ((norm_nonneg _).trans hdis) hz.le)
  refine ⟨hb,hc,hM,?_,hQ,?_⟩
  · exact (div_le_div_of_nonneg_right hMnorm (sq_nonneg γ)).trans
      ((le_of_eq (by change 2*‖c-b‖*‖I‖/γ^2 = (‖c-b‖/‖z‖)*(2*‖z‖*‖I‖/γ^2);field_simp)).trans hprod)
  · rw [hQnorm]
    calc
      _ = 3*((‖c-b‖/‖z‖)*(2*‖z‖*‖I‖/γ^2)) := by dsimp only [I];field_simp;ring
      _ ≤ 3*((A/‖z‖)*B) := mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = _ := (mul_assoc _ _ _).symm

/-- At the actual exterior pole the change to the donor's mean costs the
source diameter divided by its distance, times the full-age dipole bound. -/
theorem on_matched_stage {T q L B δ Tplus Cgeometry K ta S rn ap Rpair Cpair Cgrow E a C₀ : ℝ}
    {N k : ℕ} {hq0 : 1 < q} (hT : 0 < T) (hT1 : T ≤ 1) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hSmall : 136*Scales.h L^Scales.beta q < δ) (hta : 0 ≤ ta) (hS : 0 < S)
    (hnN : k+1 ≤ N) (p : Parameters q L B N) {u : ℝ → VortexState} (ha : a < 0)
    (hsource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ sout : ℝ) (hsout : 0 ≤ sout)
    (hEnd : time ta (Scales.tau q L (k+1)) sout + Scales.tau q L (k+1)*S ≤ T)
    (hCg : 0 ≤ Cgrow) (hE : E ≤ 1) (rot : Circle) :
    let n := k+1
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let τ := Scales.tau q L n
    let te := time ta τ sout
    let Z := TransportedCanonicalReference.reference T Ω
    MatchedTriggeredOutgoingImpulse.OutgoingStageData q L T te S rn ap Rpair Cpair Cgrow K E N n Ω μ u rot →
    FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L j : Plane)) (δ*Scales.R L j) → μ j i t x=0) →
    ∀ v ∈ Icc (0:ℝ) S, ∀ X ∈ Metric.closedBall (Z (time te τ v)+(Scales.R L k : Plane)) (2*δ*Scales.R L k),
      let t := time te τ v
      let dR := Scales.d q L k
      let γ := Scales.Gamma q L n/Scales.Gamma q L k
      let σ := Scales.sigma q L k
      let r := Scales.timeRatio q L k
      let b := dR⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) te t
      let c := SourceRigidResidual.mean (fun i => center (density dR 1 (μ n i t)))
      let z := dR⁻¹ • X-b
      let D := ‖z‖
      let ω := ClusterEnergy.vorticity (fun i => γ*strength i) (fun i => density dR 1 (μ n i t))
      let I := ∫ x : Plane, ω x • x
      let age := t/Scales.tau q L k
      let cost := 1024*fullAgeConstant Cgeometry K*Real.exp 64*(Scales.positionRatio q L k)^2*(r*age+age^2)
      let width := Cgrow*(σ+(γ/σ)*(r*v))
      let M := tensorMoment ω c-tensorMoment ω b
      let Q := thirdContraction z (tensorMoment ω c)-thirdContraction z (tensorMoment ω b)
      0 < D ∧ (∫ x : Plane, ω x) = 0 ∧ Integrable (fun x : Plane => ω x • x) volume ∧
      Integrable (fun x : Plane => ω x • tensor (x-b) (x-b)) volume ∧
      Integrable (fun x : Plane => ω x • tensor (x-c) (x-c)) volume ∧
      ‖c-b‖ ≤ width ∧ M = -(tensor (c-b) I + tensor I (c-b)) ∧ ‖M‖/γ^2 ≤ width/D*cost ∧
      Q = antiLinear (6*Complex.I*star (c-b)*star I/(star z)^4) ∧
      ‖Q‖/(γ^2/D^4) ≤ 3*(width/D)*cost := by
  dsimp only
  intro hStage hFull hMacro v hv X hX
  let n := k+1
  let Ω := (e ψ).vorticity
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let τ := Scales.tau q L n
  let te := time ta τ sout
  let t := time te τ v
  let dR := Scales.d q L k
  let Z := TransportedCanonicalReference.reference T Ω
  let γ := Scales.Gamma q L n/Scales.Gamma q L k
  let ν := fun i : Fin 4 => density dR 1 (μ n i t)
  let b := dR⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) te t
  let c := SourceRigidResidual.mean (fun i => center (ν i))
  let z := dR⁻¹ • X-b
  let w := fun i : Fin 4 => γ*strength i
  let ω := ClusterEnergy.vorticity w ν
  let donorBallCenter := dR⁻¹ • (Z t+(Scales.R L n : Plane))
  let rad := δ*Scales.R L n/dR
  have hτ : 0 < τ := Scales.tau_pos q L n
  have hdR : 0 < dR := Scales.d_pos q L k
  have hγ : 0 < γ := div_pos (Scales.Gamma_pos q L n) (Scales.Gamma_pos q L k)
  have ht : t ∈ Icc (0:ℝ) T := ⟨add_nonneg (add_nonneg hta (mul_nonneg hτ.le hsout)) (mul_nonneg hτ.le hv.1),
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 hτ.le)).trans hEnd⟩
  obtain ⟨hFlow,_,_,_,_,hTags,hProps,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hNow (i : Fin 4) := IntervalClusterEnergy.transported_patch_properties (by norm_num : (0:ℝ)<1)
    hFlow (hTags n i) (hProps n hnN i).1 (hProps n hnN i).2.1 (hProps n hnN i).2.2.1
    (hProps n hnN i).2.2.2.1 (t:=t) ⟨ht.1,ht.2.trans hT1⟩
  have hProb (i : Fin 4) := SourceProbabilityMoments.probability hdR (hNow i).1 (hNow i).2.1
    (hNow i).2.2.1 (hNow i).2.2.2 (hMacro t ht n hnN i)
  have h1 := ClusterEnergy.memLp_vorticity w ν (fun i => (hProb i).1)
  have hTop := ClusterEnergy.memLp_vorticity w ν (fun i => (hProb i).2.1)
  have hMass : (∫ x : Plane, ω x) = 0 := ClusterEnergy.neutral_of_unit_masses w ν
    (fun i => (hProb i).1) (fun i => (hProb i).2.2.2.1) (by simp [w,Fin.sum_univ_four,strength])
  have hSupport : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall 0 (rad+‖donorBallCenter‖) → ω x = 0 := by
    apply ClusterEnergy.support_vorticity w ν
    intro i
    apply ((hProb i).2.2.2.2).mono
    intro x hx hout
    have hinc : Metric.closedBall donorBallCenter rad ⊆ Metric.closedBall (0:Plane) (rad+‖donorBallCenter‖) :=
      Metric.closedBall_subset_closedBall' (by rw [dist_zero_right])
    exact hx fun hin => hout (hinc hin)
  have hcenter i : center (ν i) = dR⁻¹ • center (μ n i t) :=
    (SourceProbabilityMoments.centroid hdR (hNow i).2.1 (hMacro t ht n hnN i)).2.2
  have hc : c = dR⁻¹ • SourceRigidResidual.mean (fun i => center (μ n i t)) := by
    simp only [c,SourceRigidResidual.mean,Vortex.centroid,hcenter,Complex.real_smul]
    ring
  have hDsm := displacement_at rot ha hsource hCg hE hStage v hv
  change ‖dR⁻¹ • SourceRigidResidual.mean (fun i => center (μ n i t))-b‖ ≤
    Cgrow*(Scales.sigma q L k+(γ/Scales.sigma q L k)*(Scales.timeRatio q L k*v)) at hDsm
  rw [←hc] at hDsm
  obtain ⟨_,_,hPay⟩ := ActualCurrentImpulseDipolePaymentHelper.current_dipole_at hT hT1 hq hL hScale
    hδ hδmax hSmall hta hS hnN p (u 0) he ψ sout hsout hEnd hFull hMacro
  obtain ⟨_,_,hI,_,_,hD,_,_,_,hP⟩ := hPay v hv X hX
  obtain ⟨hb,hc',hM,hMb,hQ,hQb⟩ := origin_cost (memLp_one_iff_integrable.mp h1) hTop hSupport
    hMass b c z hγ hD hDsm hP
  exact ⟨hD,hMass,hI,hb,hc',hDsm,hM,hMb,hQ,hQb⟩

end EulerLean.Patch.MatchedOutgoingMomentOrigin
