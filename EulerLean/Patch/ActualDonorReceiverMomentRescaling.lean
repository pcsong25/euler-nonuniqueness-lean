import EulerLean.Patch.ComplexMomentTensor
import EulerLean.Patch.SourceProbabilityMoments

/-! Same-original-time donor/receiver moment units.
Probability densities always have divisor ONE; gamma is a separate signed
circulation factor. The prescribed origin scales with the same physical
point. Current impulse remains literal. No model, event, phase or field
approximation is inferred by this static change of units.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualDonorReceiverMomentRescalingHelper
open Set Filter MeasureTheory Euler CanonicalSpatialRescaling
open ComplexMomentTensor Vortex.SignedMoment CorrectedEnergyStatic
open scoped ENNReal

theorem probability_density_comp {sigma dR dD : ℝ}
    (hSigma : 0 < sigma) (_hdR : 0 < dR) (hD : dD = sigma*dR)
    (mu : Plane → ℝ) :
    density dR 1 mu = density sigma⁻¹ 1 (density dD 1 mu) := by
  funext y
  have hArg : (sigma*dR)*sigma⁻¹ = dR := by
    field_simp
  simp only [density,div_one,hD,smul_smul,hArg]
  field_simp

theorem signed_moments_rescale {omegaD : Plane → ℝ} {sigma gamma R : ℝ}
    (hSigma : 0 < sigma) (_hGamma : 0 < gamma)
    (hTop : MemLp omegaD ⊤ volume)
    (hCarrier : ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall 0 R → omegaD y = 0) (bD : Plane) :
    let omegaR := fun y => gamma * density sigma⁻¹ 1 omegaD y
    let bR := sigma • bD
    Integrable (fun y : Plane => omegaD y • tensor (y-bD) (y-bD)) volume ∧
    Integrable (fun y : Plane => omegaR y • tensor (y-bR) (y-bR)) volume ∧
    Integrable (fun y : Plane => omegaD y • (y-bD)^2) volume ∧
    Integrable (fun y : Plane => omegaR y • (y-bR)^2) volume ∧
    Integrable (fun y : Plane => omegaD y • y) volume ∧
    Integrable (fun y : Plane => omegaR y • y) volume ∧
    MemLp omegaR ⊤ volume ∧
    (∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall 0 (sigma*R) → omegaR y = 0) ∧
    tensorMoment omegaR bR = (gamma*sigma^2) • tensorMoment omegaD bD ∧
    (∫ y : Plane,omegaR y • (y-bR)^2) =
      (gamma*sigma^2) • (∫ y : Plane,omegaD y • (y-bD)^2) ∧
    (∫ y : Plane,omegaR y • y) =
      (gamma*sigma) • (∫ y : Plane,omegaD y • y) := by
  dsimp only
  let rho := density sigma⁻¹ 1 omegaD
  let omegaR := fun y => gamma*rho y
  let bR := sigma • bD
  have hInv : 0 < sigma⁻¹ := inv_pos.mpr hSigma
  have hRTop : MemLp omegaR ⊤ volume :=
    (SpatialLpScaling.memLp_density hInv 1 hTop).const_mul gamma
  have hRCarrier : ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall 0 (sigma*R) → omegaR y = 0 := by
    have hh := SourceProbabilityMoments.carrier hInv hCarrier
    have hh' : ∀ᵐ y ∂(volume : Measure Plane),
        y ∉ Metric.closedBall 0 (sigma*R) → rho y = 0 := by
      simpa only [inv_inv,smul_zero,div_eq_mul_inv,mul_comm] using hh
    filter_upwards [hh'] with y hy
    intro hout
    change gamma*rho y = 0
    rw [hy hout,mul_zero]
  have hD := ComplexMomentTensor.data hTop hCarrier bD
  have hR := ComplexMomentTensor.data hRTop hRCarrier bR
  have hDFirst : Integrable (fun y : Plane => omegaD y • y) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hCarrier continuousOn_id
  have hRFirst : Integrable (fun y : Plane => omegaR y • y) volume :=
    CenteredDensityEstimate.integrable_weighted hRTop hRCarrier continuousOn_id
  have hArg (y : Plane) : sigma • (sigma⁻¹ • y-bD) = y-bR := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hSigma.ne',one_smul]
  have hTensor (y : Plane) :
      tensor (sigma • (y-bD)) (sigma • (y-bD)) = sigma^2 • tensor (y-bD) (y-bD) := by
    rw [tensor_smul_left,tensor_smul_right,smul_smul,pow_two]
  have hTensorInt (y : Plane) :
      omegaD y • tensor (sigma • (y-bD)) (sigma • (y-bD)) =
        sigma^2 • (omegaD y • tensor (y-bD) (y-bD)) := by
    rw [hTensor,smul_comm (omegaD y) (sigma^2)]
  have hTensorI : Integrable
      (fun y : Plane => omegaD y • tensor (sigma • (y-bD)) (sigma • (y-bD))) volume :=
    (hD.1.smul (sigma^2)).congr (Eventually.of_forall fun y => (hTensorInt y).symm)
  have hTensorChange := SpatialDensityMoments.weighted_integral_comp_dilation hInv omegaD
    (fun y : Plane => tensor (sigma • (y-bD)) (sigma • (y-bD))) hTensorI
  have hTensorR : (∫ y : Plane,rho y • tensor (y-bR) (y-bR)) =
      sigma^2 • tensorMoment omegaD bD := by
    calc
      _ = ∫ y : Plane,rho y • tensor (sigma • (sigma⁻¹ • y-bD))
          (sigma • (sigma⁻¹ • y-bD)) := by simp only [hArg]
      _ = ∫ y : Plane,omegaD y • tensor (sigma • (y-bD)) (sigma • (y-bD)) :=
        hTensorChange.2
      _ = _ := by
        rw [integral_congr_ae (Eventually.of_forall hTensorInt),integral_smul]
        rfl
  have hSquare (y : Plane) : (sigma • (y-bD))^2 = sigma^2 • (y-bD)^2 := by
    simp only [Complex.real_smul,mul_pow,Complex.ofReal_pow]
  have hSquareInt (y : Plane) : omegaD y • (sigma • (y-bD))^2 =
      sigma^2 • (omegaD y • (y-bD)^2) := by
    rw [hSquare,smul_comm (omegaD y) (sigma^2)]
  have hSquareI : Integrable (fun y : Plane => omegaD y • (sigma • (y-bD))^2) volume :=
    (hD.2.1.smul (sigma^2)).congr (Eventually.of_forall fun y => (hSquareInt y).symm)
  have hSquareChange := SpatialDensityMoments.weighted_integral_comp_dilation hInv omegaD
    (fun y : Plane => (sigma • (y-bD))^2) hSquareI
  have hSquareR : (∫ y : Plane,rho y • (y-bR)^2) =
      sigma^2 • (∫ y : Plane,omegaD y • (y-bD)^2) := by
    calc
      _ = ∫ y : Plane,rho y • (sigma • (sigma⁻¹ • y-bD))^2 := by simp only [hArg]
      _ = ∫ y : Plane,omegaD y • (sigma • (y-bD))^2 := hSquareChange.2
      _ = _ := by rw [integral_congr_ae (Eventually.of_forall hSquareInt),integral_smul]
  have hFirstR : (∫ y : Plane,rho y • y) = sigma • (∫ y : Plane,omegaD y • y) := by
    simpa only [CorrectedEnergyStatic.center,inv_inv] using
      (SpatialDensityMoments.first_moment hInv hDFirst).2
  refine ⟨hD.1,hR.1,hD.2.1,hR.2.1,hDFirst,hRFirst,hRTop,hRCarrier,?_,?_,?_⟩
  · change (∫ y : Plane,(gamma*rho y) • tensor (y-bR) (y-bR)) = _
    simp_rw [mul_smul]
    rw [integral_smul,hTensorR,smul_smul]
  · change (∫ y : Plane,(gamma*rho y) • (y-bR)^2) = _
    simp_rw [mul_smul]
    rw [integral_smul,hSquareR,smul_smul]
  · change (∫ y : Plane,(gamma*rho y) • y) = _
    simp_rw [mul_smul]
    rw [integral_smul,hFirstR,smul_smul]

theorem four_tag_rescale {nuD : Fin 4 → Plane → ℝ} {sigma gamma R : ℝ}
    (hSigma : 0 < sigma) (hGamma : 0 < gamma)
    (hTop : ∀ i, MemLp (nuD i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ y ∂(volume : Measure Plane),0 ≤ nuD i y)
    (hmass : ∀ i,(∫ y : Plane,nuD i y) = 1)
    (hCarrier : ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall 0 R → nuD i y = 0) (bD : Plane) :
    let nuR := fun i => density sigma⁻¹ 1 (nuD i)
    let omegaD := ClusterEnergy.vorticity Vortex.ConfigurationField.strength nuD
    let omegaR := ClusterEnergy.vorticity (fun i => gamma*Vortex.ConfigurationField.strength i) nuR
    let bR := sigma • bD
    (∀ i, MemLp (nuD i) ⊤ volume) ∧
    (∀ i, ∀ᵐ y ∂(volume : Measure Plane),0 ≤ nuD i y) ∧
    (∀ i,(∫ y : Plane,nuD i y) = 1) ∧
    (∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall 0 R → nuD i y = 0) ∧
    (∀ i, MemLp (nuR i) 1 volume ∧ MemLp (nuR i) ⊤ volume ∧
      (∀ᵐ y ∂(volume : Measure Plane),0 ≤ nuR i y) ∧
      (∫ y : Plane,nuR i y) = 1 ∧
      (∀ᵐ y ∂(volume : Measure Plane),
        y ∉ Metric.closedBall 0 (sigma*R) → nuR i y = 0) ∧
      Integrable (fun y : Plane => nuD i y • y) volume ∧
      Integrable (fun y : Plane => nuR i y • y) volume ∧
      center (nuR i) = sigma • center (nuD i)) ∧
    MemLp omegaD ⊤ volume ∧
    (∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall 0 R → omegaD y = 0) ∧
    Integrable (fun y : Plane => omegaD y • tensor (y-bD) (y-bD)) volume ∧
    Integrable (fun y : Plane => omegaR y • tensor (y-bR) (y-bR)) volume ∧
    Integrable (fun y : Plane => omegaD y • (y-bD)^2) volume ∧
    Integrable (fun y : Plane => omegaR y • (y-bR)^2) volume ∧
    Integrable (fun y : Plane => omegaD y • y) volume ∧
    Integrable (fun y : Plane => omegaR y • y) volume ∧
    MemLp omegaR ⊤ volume ∧
    (∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall 0 (sigma*R) → omegaR y = 0) ∧
    tensorMoment omegaR bR = (gamma*sigma^2) • tensorMoment omegaD bD ∧
    (∫ y : Plane,omegaR y • (y-bR)^2) =
      (gamma*sigma^2) • (∫ y : Plane,omegaD y • (y-bD)^2) ∧
    (∫ y : Plane,omegaR y • y) =
      (gamma*sigma) • (∫ y : Plane,omegaD y • y) := by
  dsimp only
  let nuR := fun i => density sigma⁻¹ 1 (nuD i)
  let omegaD := ClusterEnergy.vorticity Vortex.ConfigurationField.strength nuD
  let omegaR := ClusterEnergy.vorticity (fun i => gamma*Vortex.ConfigurationField.strength i) nuR
  have hInv : 0 < sigma⁻¹ := inv_pos.mpr hSigma
  have hDTop : MemLp omegaD ⊤ volume :=
    ClusterEnergy.memLp_vorticity Vortex.ConfigurationField.strength nuD hTop
  have hDCarrier : ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall 0 R → omegaD y = 0 :=
    ClusterEnergy.support_vorticity Vortex.ConfigurationField.strength nuD hCarrier
  have hReceiver : omegaR = fun y => gamma*density sigma⁻¹ 1 omegaD y := by
    funext y
    simp only [omegaR,omegaD,nuR,ClusterEnergy.vorticity,density,div_one,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨hTop,hpos,hmass,hCarrier,?_,hDTop,hDCarrier,?_⟩
  · intro i
    have hDOne : MemLp (nuD i) 1 volume := by
      apply memLp_one_iff_integrable.mpr
      simpa only [smul_eq_mul,mul_one] using
        (CenteredDensityEstimate.integrable_weighted (hTop i) (hCarrier i)
          (f := fun _ => (1 : ℝ)) continuousOn_const)
    have hp := SourceProbabilityMoments.probability hInv hDOne (hTop i) (hpos i) (hmass i) (hCarrier i)
    have hf := SourceProbabilityMoments.centroid hInv (hTop i) (hCarrier i)
    refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,?_,hf.1,hf.2.1,?_⟩
    · simpa only [inv_inv,smul_zero,div_eq_mul_inv,mul_comm] using hp.2.2.2.2
    · simpa only [inv_inv] using hf.2.2
  · have hh := signed_moments_rescale hSigma hGamma hDTop hDCarrier bD
    have hReceiverApply (y : Plane) : omegaR y = gamma*density sigma⁻¹ 1 omegaD y :=
      congrFun hReceiver y
    simpa only [←hReceiver,←hReceiverApply] using hh

end EulerLean.Patch.ActualDonorReceiverMomentRescalingHelper
