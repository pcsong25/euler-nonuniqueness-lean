import EulerLean.Patch.ActualFourProbabilityPostQuadraticRemainder
import EulerLean.Patch.HierarchyExteriorReferenceConfinementC1
import EulerLean.Patch.HierarchyOutgoingPairReceiverModelC1
import EulerLean.Patch.SourceCenteredCarrierScalingC1
import EulerLean.Vortex.ActualExteriorMeanDisplacement

import EulerLean.Patch.StoppedHierarchySeparation

/-! PRIVATE geometry for source44's actual sharp remainder application.
The future variance/support payment is not yet implemented. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OutgoingSharpStagePaymentHelper

private theorem macro_taylor_geometry {δ R S d r : ℝ}
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hR : 0 < R) (hS : 0 ≤ S)
    (hSR : S ≤ R/8) (hd : 0 < d) (hr : 0 < r) (hsmall : 8*r ≤ δ*S)
    (Z X B c : Plane)
    (hX : X ∈ Metric.closedBall (Z+(R:Plane)) (2*δ*R))
    (hB : B ∈ Metric.closedBall (Z+(S:Plane)) (2*δ*S))
    (hc : c ∈ Metric.closedBall (Z+(S:Plane)) (δ*S)) :
    let x := d⁻¹ • X
    let b := d⁻¹ • B
    let cR := d⁻¹ • c
    0 < r/d ∧ 0 < ‖x-b‖ ∧ ‖cR-b‖ ≤ ‖x-b‖/2 ∧ 8*(r/d) ≤ ‖x-b‖ := by
  have hGap := StoppedHierarchySeparation.ordered_ball_gap hδ hδmax hR.le hS hSR Z X B hX hB
  have hCB : ‖c-B‖ ≤ 3*δ*S := by
    have hc' : ‖c-(Z+(S:Plane))‖ ≤ δ*S := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hc
    have hB' : ‖(Z+(S:Plane))-B‖ ≤ 2*δ*S := by
      simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hB
    calc
      _ ≤ ‖c-(Z+(S:Plane))‖+‖(Z+(S:Plane))-B‖ := by
        simpa only [dist_eq_norm] using dist_triangle c (Z+(S:Plane)) B
      _ ≤ δ*S+2*δ*S := add_le_add hc' hB'
      _ = _ := by ring
  have hSmall : δ*S ≤ R/512 := by
    calc
      _ ≤ (1/64:ℝ)*S := mul_le_mul_of_nonneg_right hδmax hS
      _ ≤ (1/64:ℝ)*(R/8) := mul_le_mul_of_nonneg_left hSR (by norm_num)
      _ = _ := by ring
  have hCenter : ‖c-B‖ ≤ ‖X-B‖/2 := by linarith only [hCB,hSmall,hGap,hR]
  have hFar : 8*r ≤ ‖X-B‖ := hsmall.trans (hSmall.trans (by linarith only [hGap,hR]))
  have hDist : 0 < ‖X-B‖ := (half_pos hR).trans_le hGap
  have hNorm (u v : Plane) : ‖d⁻¹ • u-d⁻¹ • v‖ = d⁻¹*‖u-v‖ := by
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le]
  dsimp only
  refine ⟨div_pos hr hd,?_,?_,?_⟩
  · rw [hNorm]
    exact mul_pos (inv_pos.mpr hd) hDist
  · rw [hNorm,hNorm]
    calc
      _ ≤ d⁻¹*(‖X-B‖/2) := mul_le_mul_of_nonneg_left hCenter (inv_pos.mpr hd).le
      _ = _ := by ring
  · rw [hNorm]
    calc
      _ = d⁻¹*(8*r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hFar (inv_pos.mpr hd).le

end EulerLean.Patch.OutgoingSharpStagePaymentHelper

/-! Extension milestone: the preceding54-line geometry block and its original
historical doc are preserved exactly. The actual variance/support, midpoint,
finite-cost and clock helpers below are now implemented. The final sharp-field
application and the one-parent wrapper remain unwritten pending the public
sharp_density_at_point release; this is not the complete stage-payment theorem. -/

namespace EulerLean.Patch.OutgoingSharpStagePaymentHelper
open Set Filter MeasureTheory Euler CorrectedEnergyStatic CanonicalSpatialRescaling
open Vortex ConfigurationField GeneralPairs
open HierarchyOutgoingPairReceiverModelHelper HierarchyOutgoingPairTensorMomentHelper
open scoped ENNReal

/-- Actual weighted rows precede the variance identities and carrier payment. -/
private theorem receiver_variance_support_at
    {T q L δ tin K Cmom E a S Rpair Cpair : ℝ} {nPrev : ℕ}
    {Ω : ℝ → Plane → ℝ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ}
    (u : ℝ → VortexState) (qrot : Circle)
    (hModel : ReceiverUnitModelData T q L δ nPrev Ω μ tin K Cmom E a u qrot)
    (hBounds : HierarchyAllFourNeutralPairsMomentSupportC1.AllFourBounds
      (Scales.d q L (nPrev+1)) (Scales.tau q L (nPrev+1)) tin Rpair Cpair
      (Scales.eta q L (nPrev+1)) S (tin/Scales.tau q L (nPrev+1)) (μ (nPrev+1))
      (SourceNormalizationExteriorC1.components tin (Scales.tau q L (nPrev+1))
        (Scales.d q L (nPrev+1)) (μ (nPrev+1))))
    (hRpair : 0 < Rpair) (ha : a ∈ Icc (0:ℝ) S) :
    let n := nPrev+1
    let sigma := Scales.d q L n/Scales.d q L nPrev
    let eta := Scales.eta q L n
    let t := SourceNormalizationJetsC1.time tin (Scales.tau q L n) a
    let nuD := fun i => SourceNormalizationExteriorC1.components tin
      (Scales.tau q L n) (Scales.d q L n) (μ n) i a
    let nuR := fun i => density (Scales.d q L nPrev) 1 (μ n i t)
    let rSup := sigma*(Rpair/2)
    ReceiverUnitModelData T q L δ nPrev Ω μ tin K Cmom E a u qrot ∧
    (∀ i, Integrable (fun x:Plane => nuD i x • x) volume ∧
      Integrable (fun x:Plane => nuD i x*‖x-center (nuD i)‖^2) volume ∧
      Integrable (fun x:Plane => nuR i x • x) volume ∧
      Integrable (fun x:Plane => nuR i x*‖x-center (nuR i)‖^2) volume) ∧
    (∀ i, MemLp (nuR i) 1 volume ∧ MemLp (nuR i) ⊤ volume ∧
      (∀ᵐ x ∂(volume:Measure Plane), 0 ≤ nuR i x) ∧ (∫ x:Plane,nuR i x)=1) ∧
    (∀ i, variance (nuR i)=sigma^2*variance (nuD i) ∧
      0 ≤ variance (nuD i) ∧ 0 ≤ variance (nuR i)) ∧
    (∑ i:Fin 4,variance (nuR i)) ≤ 2*Cpair*sigma^2*eta^2 ∧
    0 < rSup ∧
    ∀ i, ∀ᵐ x ∂(volume:Measure Plane),
      x ∉ Metric.closedBall (center (nuR i)) rSup → nuR i x=0 := by
  dsimp only
  let n := nPrev+1
  let sigma := Scales.d q L n/Scales.d q L nPrev
  let t := SourceNormalizationJetsC1.time tin (Scales.tau q L n) a
  let nuD := fun i => SourceNormalizationExteriorC1.components tin
    (Scales.tau q L n) (Scales.d q L n) (μ n) i a
  let nuR := fun i => density (Scales.d q L nPrev) 1 (μ n i t)
  have hSigma : 0 < sigma := div_pos (Scales.d_pos q L n) (Scales.d_pos q L nPrev)
  have hFirstD (i:Fin 4) : Integrable (fun x:Plane => nuD i x • x) volume :=
    (hModel.1.2.1 i).1
  have hSquareD (i:Fin 4) :
      Integrable (fun x:Plane => nuD i x*‖x-center (nuD i)‖^2) volume :=
    (hModel.1.2.1 i).2.2.2.1
  have hDilate (i:Fin 4) : nuR i=density sigma⁻¹ 1 (nuD i) :=
    hModel.2.2.2.2.1 i
  have hFirstR (i:Fin 4) := SpatialDensityMoments.first_moment (inv_pos.mpr hSigma) (hFirstD i)
  have hVariance (i:Fin 4) := SpatialDensityMoments.variance
    (inv_pos.mpr hSigma) (hFirstD i) (hSquareD i)
  have hRec (i:Fin 4) := hModel.2.1.2.2.2.2.1 i
  have hCenter (i:Fin 4) : center (nuR i)=sigma • center (nuD i) := by
    rw [hDilate]
    simpa only [inv_inv] using (hFirstR i).2
  have hVarEq (i:Fin 4) : variance (nuR i)=sigma^2*variance (nuD i) := by
    rw [hDilate]
    simpa only [inv_inv] using (hVariance i).2
  have hVarD (i:Fin 4) : 0 ≤ variance (nuD i) := by
    apply integral_nonneg_of_ae
    filter_upwards [(hModel.1.1 i).2.2.1] with x hx
    exact mul_nonneg hx (sq_nonneg _)
  have hVarR (i:Fin 4) : 0 ≤ variance (nuR i) := by
    rw [hVarEq]
    exact mul_nonneg (sq_nonneg sigma) (hVarD i)
  refine ⟨hModel,?_,?_,fun i => ⟨hVarEq i,hVarD i,hVarR i⟩,?_,
    mul_pos hSigma (half_pos hRpair),?_⟩
  · intro i
    refine ⟨hFirstD i,hSquareD i,?_,?_⟩
    · change Integrable (fun x:Plane => nuR i x • x) volume
      rw [hDilate]
      exact (hFirstR i).1
    · change Integrable (fun x:Plane => nuR i x*‖x-center (nuR i)‖^2) volume
      rw [hDilate]
      exact (hVariance i).1
  · intro i
    exact ⟨(hRec i).1,(hRec i).2.1,(hRec i).2.2.1,(hRec i).2.2.2.1⟩
  · calc
      _ = ∑ i:Fin 4,sigma^2*variance (nuD i) := Finset.sum_congr rfl (fun i _ => hVarEq i)
      _ = sigma^2*(∑ i:Fin 4,variance (nuD i)) := (Finset.mul_sum _ _ _).symm
      _ ≤ sigma^2*(2*Cpair*(Scales.eta q L n)^2) :=
        mul_le_mul_of_nonneg_left (hBounds a ha).1 (sq_nonneg sigma)
      _ = _ := by ring
  · intro i
    have hDonor := ((hBounds a ha).2 i).2.2.2.2.2.1
    change ∀ᵐ x ∂(volume:Measure Plane),
      x ∉ Metric.closedBall (center (nuD i)) (Rpair/2) → nuD i x=0 at hDonor
    have hCarrier := SourceProbabilityMoments.carrier (inv_pos.mpr hSigma) hDonor
    change ∀ᵐ x ∂(volume:Measure Plane),
      x ∉ Metric.closedBall (center (nuR i)) (sigma*(Rpair/2)) → nuR i x=0
    rw [hCenter,hDilate]
    simpa only [inv_inv,div_inv_eq_mul,mul_comm] using hCarrier

end EulerLean.Patch.OutgoingSharpStagePaymentHelper


namespace EulerLean.Patch.OutgoingSharpStagePaymentHelper
open Set Filter MeasureTheory Euler CorrectedEnergyStatic
open Vortex ConfigurationField GeneralPairs

private theorem radius_pair_absorption {sigma Rpair ap:ℝ}
    (hSigma:0<sigma) (hRpair:0<Rpair) (hap:ap≤1/2) (hRadius:Rpair≤ap/64)
    (y:Configuration) (hFirst:ap<‖d₁ y‖) (hSecond:ap<‖d₂ y‖) :
    0<sigma*(Rpair/2) ∧ sigma*(Rpair/2)≤sigma ∧
    sigma*(Rpair/2)<‖d₁ (fun i=>sigma • y i)‖/128 ∧
    sigma*(Rpair/2)<‖d₂ (fun i=>sigma • y i)‖/128 := by
  have hr:Rpair/2≤ap/128:=by linarith only [hRadius]
  have hs:Rpair/2≤1:=by linarith only [hRadius,hap]
  have hScale1:d₁ (fun i=>sigma • y i)=sigma • d₁ y:=by simp only [d₁,smul_sub]
  have hScale2:d₂ (fun i=>sigma • y i)=sigma • d₂ y:=by simp only [d₂,smul_sub]
  have hPay {v:ℝ} (hv:ap<v):sigma*(Rpair/2)<sigma*v/128:=by
    have h0:=mul_le_mul_of_nonneg_left hr hSigma.le
    have h1:=mul_lt_mul_of_pos_left hv hSigma
    linarith only [h0,h1]
  refine ⟨mul_pos hSigma (half_pos hRpair),?_,?_,?_⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hSigma.le
  · rw [hScale1,norm_smul,Real.norm_of_nonneg hSigma.le]
    exact hPay hFirst
  · rw [hScale2,norm_smul,Real.norm_of_nonneg hSigma.le]
    exact hPay hSecond

/-- The actual old Em growth and q/pair geometry pay the original exterior offset. -/
private theorem actual_midpoint_centroid_bounds {K a S Cstar E Md:ℝ}
    (hK:16≤K) (ha:0≤a) (haS:a≤S) (hCstar:0≤Cstar) (hMd:0≤Md)
    (hSmall:Cstar*(E+Md*S)≤1/8)
    (y:Configuration) (b:Plane) (qrot:Circle) {u:ℝ→VortexState}
    (hu:HasDerivAt u (isolatedField (u a)) a) (hfree:u a∈Vortex.collisionFree)
    (hEm:‖m₁ y-b-m₁ (SourceArcCenteredReference.reference qrot u a)‖+
      ‖m₂ y-b-m₂ (SourceArcCenteredReference.reference qrot u a)‖≤
      Cstar*(E*(1+a)+Md*(a+a^2)))
    (hQ:‖GeneralPairs.q y‖≤7*(K+a)) (hd1:‖d₁ y‖≤2) (hd2:‖d₂ y‖≤2) :
    ‖m₁ y-b‖≤4*(K+a) ∧ ‖m₂ y-b‖≤4*(K+a) ∧
    ∀i:Fin 4,‖y i-b‖≤5*(K+a) := by
  have hAge:E+Md*a≤E+Md*S:=add_le_add_right (mul_le_mul_of_nonneg_left haS hMd) E
  have hPaid:Cstar*(E+Md*a)≤1/8:=
    (mul_le_mul_of_nonneg_left hAge hCstar).trans hSmall
  have hEmSmall:‖m₁ y-b-m₁ (SourceArcCenteredReference.reference qrot u a)‖+
      ‖m₂ y-b-m₂ (SourceArcCenteredReference.reference qrot u a)‖≤(1+a)/8:=by
    calc
      _≤Cstar*(E*(1+a)+Md*(a+a^2)):=hEm
      _=(1+a)*(Cstar*(E+Md*a)):=by ring
      _≤(1+a)*(1/8):=mul_le_mul_of_nonneg_left hPaid (by linarith only [ha])
      _=_:=by ring
  have hMean:‖SourceRigidResidual.mean y-b‖≤(1+a)/16:=by
    have hh:=(ActualExteriorMeanDisplacement.reference_mean_displacement y b qrot hu hfree).2.2.1
    exact hh.trans (by linarith only [hEmSmall])
  have hm1:m₁ y-b=(SourceRigidResidual.mean y-b)+GeneralPairs.q y/2:=by
    dsimp only [SourceRigidResidual.mean,Vortex.centroid,m₁,m₂,GeneralPairs.q]
    ring
  have hm2:m₂ y-b=(SourceRigidResidual.mean y-b)+(-(GeneralPairs.q y/2)):=by
    dsimp only [SourceRigidResidual.mean,Vortex.centroid,m₁,m₂,GeneralPairs.q]
    ring
  have hMid (m:Plane) (hm:m-b=(SourceRigidResidual.mean y-b)+GeneralPairs.q y/2 ∨
      m-b=(SourceRigidResidual.mean y-b)+(-(GeneralPairs.q y/2))):‖m-b‖≤4*(K+a):=by
    have h0:‖m-b‖≤‖SourceRigidResidual.mean y-b‖+‖GeneralPairs.q y‖/2:=by
      rcases hm with hm|hm
      · rw [hm]
        simpa only [norm_div,Complex.norm_ofNat] using norm_add_le (SourceRigidResidual.mean y-b) (GeneralPairs.q y/2)
      · rw [hm]
        simpa only [norm_neg,norm_div,Complex.norm_ofNat] using norm_add_le (SourceRigidResidual.mean y-b) (-(GeneralPairs.q y/2))
    linarith only [h0,hMean,hQ,hK,ha]
  have hM1:=hMid (m₁ y) (Or.inl hm1)
  have hM2:=hMid (m₂ y) (Or.inr hm2)
  have hPoint (m e:Plane) (hm:‖m-b‖≤4*(K+a)) (he:‖e‖≤2):
      ‖(m-b)+e/2‖≤5*(K+a):=by
    have hh:=norm_add_le (m-b) (e/2)
    simp only [norm_div,Complex.norm_ofNat] at hh
    linarith only [hh,hm,he,hK,ha]
  refine ⟨hM1,hM2,?_⟩
  intro i
  fin_cases i
  · change ‖y 0-b‖≤5*(K+a)
    have he:y 0-b=(m₁ y-b)+d₁ y/2:=by dsimp only [m₁,d₁];ring
    rw [he]
    exact hPoint _ _ hM1 hd1
  · change ‖y 1-b‖≤5*(K+a)
    have he:y 1-b=(m₂ y-b)+d₂ y/2:=by dsimp only [m₂,d₂];ring
    rw [he]
    exact hPoint _ _ hM2 hd2
  · change ‖y 2-b‖≤5*(K+a)
    have he:y 2-b=(m₁ y-b)+(-d₁ y)/2:=by dsimp only [m₁,d₁];ring
    rw [he]
    exact hPoint _ _ hM1 (by simpa only [norm_neg] using hd1)
  · change ‖y 3-b‖≤5*(K+a)
    have he:y 3-b=(m₂ y-b)+(-d₂ y)/2:=by dsimp only [m₂,d₂];ring
    rw [he]
    exact hPoint _ _ hM2 (by simpa only [norm_neg] using hd2)

end EulerLean.Patch.OutgoingSharpStagePaymentHelper


namespace EulerLean.Patch.OutgoingSharpStagePaymentHelper
open Set Filter MeasureTheory Euler CorrectedEnergyStatic
open Vortex ConfigurationField GeneralPairs

private theorem scaled_pair_cost {K a sigma:ℝ} (hK:16≤K) (ha:0≤a)
    (hSigma:0<sigma) (y:Configuration) (b:Plane)
    (hM1:‖m₁ y-b‖≤4*(K+a)) (hM2:‖m₂ y-b‖≤4*(K+a))
    (hD1:‖d₁ y‖≤2) (hD2:‖d₂ y‖≤2) :
    let yR:=fun i=>sigma • y i
    let bR:=sigma • b
    let A:=sigma*(1+a)
    ‖d₁ yR‖*(‖m₁ yR-bR‖+‖d₁ yR‖)^2+
      ‖d₂ yR‖*(‖m₂ yR-bR‖+‖d₂ yR‖)^2≤100*K^2*sigma*A^2 := by
  have hKa:0≤K+a:=by linarith only [hK,ha]
  have hAge:K+a≤K*(1+a):=by nlinarith only [mul_nonneg (by linarith only [hK]:0≤K-1) ha]
  have hPay (m e:Plane) (hM:‖m-b‖≤4*(K+a)) (hD:‖e‖≤2) :
      ‖sigma • e‖*(‖sigma • m-sigma • b‖+‖sigma • e‖)^2≤
        50*K^2*sigma*(sigma*(1+a))^2:=by
    have hSum:‖m-b‖+‖e‖≤5*(K+a):=by linarith only [hM,hD,hK,ha]
    have hSquare:(‖m-b‖+‖e‖)^2≤(5*(K+a))^2:=by
      exact pow_le_pow_left₀ (by positivity) hSum 2
    have hCost:‖e‖*(‖m-b‖+‖e‖)^2≤50*(K+a)^2:=by
      calc
        _≤2*(‖m-b‖+‖e‖)^2:=mul_le_mul_of_nonneg_right hD (sq_nonneg _)
        _≤2*(5*(K+a))^2:=mul_le_mul_of_nonneg_left hSquare (by norm_num)
        _=_:=by ring
    have hAgeSquare:(K+a)^2≤(K*(1+a))^2:=pow_le_pow_left₀ hKa hAge 2
    rw [←smul_sub,norm_smul,norm_smul,Real.norm_of_nonneg hSigma.le]
    calc
      _=sigma^3*(‖e‖*(‖m-b‖+‖e‖)^2):=by ring
      _≤sigma^3*(50*(K+a)^2):=mul_le_mul_of_nonneg_left hCost (pow_nonneg hSigma.le 3)
      _≤sigma^3*(50*(K*(1+a))^2):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAgeSquare (by norm_num))
          (pow_nonneg hSigma.le 3)
      _=_:=by ring
  have hScaleM1:m₁ (fun i=>sigma • y i)=sigma • m₁ y:=by
    dsimp only [m₁]
    simp only [Complex.real_smul]
    ring
  have hScaleM2:m₂ (fun i=>sigma • y i)=sigma • m₂ y:=by
    dsimp only [m₂]
    simp only [Complex.real_smul]
    ring
  have hScaleD1:d₁ (fun i=>sigma • y i)=sigma • d₁ y:=by simp only [d₁,smul_sub]
  have hScaleD2:d₂ (fun i=>sigma • y i)=sigma • d₂ y:=by simp only [d₂,smul_sub]
  dsimp only
  rw [hScaleM1,hScaleM2,hScaleD1,hScaleD2]
  have h1:=hPay (m₁ y) (d₁ y) hM1 hD1
  have h2:=hPay (m₂ y) (d₂ y) hM2 hD2
  linarith only [h1,h2]

private theorem receiver_weighted_variance_cost {K a sigma rSup Cpair eta:ℝ}
    (hK:16≤K) (ha:0≤a) (hSigma:0<sigma) (hRadius:rSup≤sigma)
    (nuR:Fin 4→Plane→ℝ) (bR:Plane)
    (hCenter:∀i,‖center (nuR i)-bR‖≤5*K*(sigma*(1+a)))
    (hVar:∀i,0≤variance (nuR i))
    (hSum:(∑i:Fin 4,variance (nuR i))≤2*Cpair*sigma^2*eta^2) :
    (∑i:Fin 4,(‖center (nuR i)-bR‖+rSup)*variance (nuR i))≤
      2*Cpair*(5*K+1)*sigma^2*(sigma*(1+a))*eta^2:=by
  have hA:0≤sigma*(1+a):=mul_nonneg hSigma.le (by linarith only [ha])
  have hSigmaA:sigma≤sigma*(1+a):=by nlinarith only [mul_nonneg hSigma.le ha]
  have hWeight (i:Fin 4):‖center (nuR i)-bR‖+rSup≤(5*K+1)*(sigma*(1+a)):=by
    linarith only [hCenter i,hRadius,hSigmaA]
  calc
    _≤∑i:Fin 4,((5*K+1)*(sigma*(1+a)))*variance (nuR i):=
      Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (hWeight i) (hVar i))
    _=((5*K+1)*(sigma*(1+a)))*(∑i:Fin 4,variance (nuR i)):=
      (Finset.mul_sum _ _ _).symm
    _≤((5*K+1)*(sigma*(1+a)))*(2*Cpair*sigma^2*eta^2):=
      mul_le_mul_of_nonneg_left hSum (mul_nonneg (by linarith only [hK]) hA)
    _=_:=by ring

private theorem remainder_clock_payment {K Cpair sigma gamma D eta a B V:ℝ}
    (hK:16≤K) (hCpair:0≤Cpair) (hSigma:0<sigma) (hGamma:0<gamma)
    (hD:0<D) (ha:0≤a)
    (hB:B≤100*K^2*sigma*(sigma*(1+a))^2)
    (hV:V≤2*Cpair*(5*K+1)*sigma^2*(sigma*(1+a))*eta^2) :
    let r:=sigma^2/gamma
    let sR:=r*a
    let vSpeed:=gamma/sigma
    let A:=sigma+vSpeed*sR
    let Cabs:=19200*K^2+2048*Cpair*(5*K+1)
    ((gamma/D^5)*(192*B+1024*V))/(gamma^2/D^4)≤
      Cabs*A/D*((r+sR)+r*eta^2) :=by
  have hA:sigma+(gamma/sigma)*((sigma^2/gamma)*a)=sigma*(1+a):=by
    field_simp [hSigma.ne',hGamma.ne']
  dsimp only
  rw [hA]
  have hCoeff:0≤(gamma/D^5)/(gamma^2/D^4):=by positivity
  have hNumerator:192*B+1024*V≤192*(100*K^2*sigma*(sigma*(1+a))^2)+
      1024*(2*Cpair*(5*K+1)*sigma^2*(sigma*(1+a))*eta^2):=by
    linarith only [hB,hV]
  have hClock:
      ((gamma/D^5)/(gamma^2/D^4))*(192*(100*K^2*sigma*(sigma*(1+a))^2)+
        1024*(2*Cpair*(5*K+1)*sigma^2*(sigma*(1+a))*eta^2))=
      (sigma*(1+a))/D*(19200*K^2*((sigma^2/gamma)+(sigma^2/gamma)*a)+
        (2048*Cpair*(5*K+1))*((sigma^2/gamma)*eta^2)):=by
    field_simp [hGamma.ne',hD.ne']
    ring
  have hr:0≤sigma^2/gamma:=div_nonneg (sq_nonneg _) hGamma.le
  have hFirst:0≤sigma^2/gamma+(sigma^2/gamma)*a:=add_nonneg hr (mul_nonneg hr ha)
  have hSecond:0≤(sigma^2/gamma)*eta^2:=mul_nonneg hr (sq_nonneg _)
  have hC1:0≤19200*K^2:=mul_nonneg (by norm_num) (sq_nonneg _)
  have hC2:0≤2048*Cpair*(5*K+1):=by positivity
  calc
    _=((gamma/D^5)/(gamma^2/D^4))*(192*B+1024*V):=by ring
    _≤((gamma/D^5)/(gamma^2/D^4))*(192*(100*K^2*sigma*(sigma*(1+a))^2)+
        1024*(2*Cpair*(5*K+1)*sigma^2*(sigma*(1+a))*eta^2)):=
      mul_le_mul_of_nonneg_left hNumerator hCoeff
    _=(sigma*(1+a))/D*(19200*K^2*((sigma^2/gamma)+(sigma^2/gamma)*a)+
        (2048*Cpair*(5*K+1))*((sigma^2/gamma)*eta^2)):=hClock
    _≤(sigma*(1+a))/D*((19200*K^2+2048*Cpair*(5*K+1))*
        ((sigma^2/gamma)+(sigma^2/gamma)*a)+
        (19200*K^2+2048*Cpair*(5*K+1))*((sigma^2/gamma)*eta^2)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC2) hFirst)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC1) hSecond)
    _=_:=by ring

end EulerLean.Patch.OutgoingSharpStagePaymentHelper


namespace EulerLean.Patch.OutgoingSharpStagePaymentHelper
open Set Filter MeasureTheory Euler CorrectedEnergyStatic CanonicalSpatialRescaling
open Vortex ConfigurationField GeneralPairs
open HierarchyOutgoingPairReceiverModelHelper
open scoped ENNReal

/-- Actual probability/moment/support and finite costs; no incoming field estimate. -/
private def ReceiverSharpCostData (T q L δ tin K Cmom Cpair Rpair E a:ℝ)
    (nPrev:ℕ) (Ω:ℝ→Plane→ℝ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ)
    (u:ℝ→VortexState) (qrot:Circle) (X:Plane):Prop:=
  let n:=nPrev+1
  let dD:=Scales.d q L n
  let dR:=Scales.d q L nPrev
  let sigma:=dD/dR
  let gamma:=Scales.Gamma q L n/Scales.Gamma q L nPrev
  let t:=SourceNormalizationJetsC1.time tin (Scales.tau q L n) a
  let nuD:=fun i=>SourceNormalizationExteriorC1.components tin (Scales.tau q L n) dD (μ n) i a
  let nuR:=fun i=>density dR 1 (μ n i t)
  let yR:=fun i=>center (nuR i)
  let bR:=dR⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin t
  let rSup:=sigma*(Rpair/2)
  let D:=‖dR⁻¹ • X-bR‖
  let A:=sigma*(1+a)
  let B:=‖d₁ yR‖*(‖m₁ yR-bR‖+‖d₁ yR‖)^2+
    ‖d₂ yR‖*(‖m₂ yR-bR‖+‖d₂ yR‖)^2
  let V:=∑i:Fin 4,(‖yR i-bR‖+rSup)*variance (nuR i)
  let r:=sigma^2/gamma
  let sR:=r*a
  let vSpeed:=gamma/sigma
  let Cabs:=19200*K^2+2048*Cpair*(5*K+1)
  ReceiverUnitModelData T q L δ nPrev Ω μ tin K Cmom E a u qrot ∧
  (∀i,Integrable (fun x:Plane=>nuD i x • x) volume ∧
    Integrable (fun x:Plane=>nuD i x*‖x-center (nuD i)‖^2) volume ∧
    Integrable (fun x:Plane=>nuR i x • x) volume ∧
    Integrable (fun x:Plane=>nuR i x*‖x-center (nuR i)‖^2) volume) ∧
  (∀i,MemLp (nuR i) 1 volume ∧ MemLp (nuR i) ⊤ volume ∧
    (∀ᵐx∂(volume:Measure Plane),0≤nuR i x) ∧ (∫x:Plane,nuR i x)=1) ∧
  (∀i,variance (nuR i)=sigma^2*variance (nuD i) ∧
    0≤variance (nuD i) ∧ 0≤variance (nuR i)) ∧
  (∑i:Fin 4,variance (nuR i))≤2*Cpair*sigma^2*(Scales.eta q L n)^2 ∧
  0<rSup ∧ rSup≤sigma ∧
  (∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (yR i) rSup→nuR i x=0) ∧
  rSup<‖d₁ yR‖/128 ∧ rSup<‖d₂ yR‖/128 ∧
  B≤100*K^2*sigma*A^2 ∧
  V≤2*Cpair*(5*K+1)*sigma^2*A*(Scales.eta q L n)^2 ∧
  ((gamma/D^5)*(192*B+1024*V))/(gamma^2/D^4)≤
    Cabs*(sigma+vSpeed*sR)/D*((r+sR)+r*(Scales.eta q L n)^2)

private theorem actual_receiver_costs_at
    {T q L δ tin K Cmom E a S Rpair Cpair Cstar ap:ℝ} {nPrev:ℕ}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (u:ℝ→VortexState) (qrot:Circle)
    (hModel:ReceiverUnitModelData T q L δ nPrev Ω μ tin K Cmom E a u qrot)
    (hBounds:HierarchyAllFourNeutralPairsMomentSupportC1.AllFourBounds
      (Scales.d q L (nPrev+1)) (Scales.tau q L (nPrev+1)) tin Rpair Cpair
      (Scales.eta q L (nPrev+1)) S (tin/Scales.tau q L (nPrev+1)) (μ (nPrev+1))
      (SourceNormalizationExteriorC1.components tin (Scales.tau q L (nPrev+1))
        (Scales.d q L (nPrev+1)) (μ (nPrev+1))))
    (hRpair:0<Rpair) (hap:ap≤1/2) (hRadius:Rpair≤ap/64)
    (ha:a∈Icc (0:ℝ) S) (hK:16≤K) (hCpair:0≤Cpair) (hCstar:0≤Cstar)
    (hSmall:Cstar*(E+HierarchyRemoteClockCapsC1.clockCap q L (nPrev+1)*S)≤1/8)
    (hu:HasDerivAt u (isolatedField (u a)) a) (hfree:u a∈Vortex.collisionFree)
    (hEm:
      let n:=nPrev+1
      let t:=SourceNormalizationJetsC1.time tin (Scales.tau q L n) a
      let y:=fun i=>center (SourceNormalizationExteriorC1.components tin
        (Scales.tau q L n) (Scales.d q L n) (μ n) i a)
      let b:=(Scales.d q L n)⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω
        (Scales.Gamma q L n) (μ n) tin t
      ‖m₁ y-b-m₁ (SourceArcCenteredReference.reference qrot u a)‖+
        ‖m₂ y-b-m₂ (SourceArcCenteredReference.reference qrot u a)‖≤
        Cstar*(E*(1+a)+HierarchyRemoteClockCapsC1.clockCap q L n*(a+a^2)))
    (hGeom:
      let y:=fun i=>center (SourceNormalizationExteriorC1.components tin
        (Scales.tau q L (nPrev+1)) (Scales.d q L (nPrev+1)) (μ (nPrev+1)) i a)
      (ap<‖d₁ y‖ ∧ ‖d₁ y‖≤2) ∧ (ap<‖d₂ y‖ ∧ ‖d₂ y‖≤2) ∧
      ‖GeneralPairs.q y‖≤7*(K+a))
    (X:Plane)
    (hD:0<‖(Scales.d q L nPrev)⁻¹ • X-(Scales.d q L nPrev)⁻¹ •
      CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L (nPrev+1))
        (μ (nPrev+1)) tin (SourceNormalizationJetsC1.time tin (Scales.tau q L (nPrev+1)) a)‖):
    ReceiverSharpCostData T q L δ tin K Cmom Cpair Rpair E a nPrev Ω μ u qrot X:=by
  let n:=nPrev+1
  let sigma:=Scales.d q L n/Scales.d q L nPrev
  let gamma:=Scales.Gamma q L n/Scales.Gamma q L nPrev
  let t:=SourceNormalizationJetsC1.time tin (Scales.tau q L n) a
  let nuD:=fun i=>SourceNormalizationExteriorC1.components tin
    (Scales.tau q L n) (Scales.d q L n) (μ n) i a
  let nuR:=fun i=>density (Scales.d q L nPrev) 1 (μ n i t)
  let yD:=fun i=>center (nuD i)
  let yR:=fun i=>center (nuR i)
  let bD:=(Scales.d q L n)⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω
    (Scales.Gamma q L n) (μ n) tin t
  let bR:=(Scales.d q L nPrev)⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω
    (Scales.Gamma q L n) (μ n) tin t
  have hSigma:0<sigma:=div_pos (Scales.d_pos q L n) (Scales.d_pos q L nPrev)
  have hGamma:0<gamma:=div_pos (Scales.Gamma_pos q L n) (Scales.Gamma_pos q L nPrev)
  have hRows:=receiver_variance_support_at u qrot hModel hBounds hRpair ha
  have hCenter:yR=fun i=>sigma • yD i:=by
    funext i
    exact (hModel.2.1.2.2.2.2.1 i).2.2.2.2.2.2.2
  have hOrigin:bR=sigma • bD:=hModel.2.2.1
  have hMd:0≤HierarchyRemoteClockCapsC1.clockCap q L n:=by
    dsimp only [HierarchyRemoteClockCapsC1.clockCap]
    exact mul_nonneg (mul_nonneg (by norm_num) (Scales.tau_pos q L n).le)
      (Real.rpow_nonneg (Scales.h_pos L).le _)
  have hMid:=actual_midpoint_centroid_bounds hK ha.1 ha.2 hCstar
    hMd hSmall yD bD qrot hu hfree
    hEm hGeom.2.2 hGeom.1.2 hGeom.2.1.2
  have hRadiusPair:=radius_pair_absorption hSigma hRpair hap hRadius yD
    hGeom.1.1 hGeom.2.1.1
  have hPairCost:=scaled_pair_cost hK ha.1 hSigma yD bD hMid.1 hMid.2.1
    hGeom.1.2 hGeom.2.1.2
  rw [←hCenter,←hOrigin] at hPairCost
  rw [←hCenter] at hRadiusPair
  have hAge:K+a≤K*(1+a):=by nlinarith only [mul_nonneg (by linarith only [hK]:0≤K-1) ha.1]
  have hCenterBound (i:Fin 4):‖center (nuR i)-bR‖≤5*K*(sigma*(1+a)):=by
    change ‖yR i-bR‖≤_
    rw [hCenter,hOrigin,←smul_sub,norm_smul,Real.norm_of_nonneg hSigma.le]
    calc
      _≤sigma*(5*(K+a)):=mul_le_mul_of_nonneg_left (hMid.2.2 i) hSigma.le
      _=5*(sigma*(K+a)):=by ring
      _≤5*(sigma*(K*(1+a))):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAge hSigma.le) (by norm_num)
      _=_:=by ring
  have hVar:∀i,0≤variance (nuR i):=fun i=>(hRows.2.2.2.1 i).2.2
  have hSum:(∑i:Fin 4,variance (nuR i))≤2*Cpair*sigma^2*(Scales.eta q L n)^2:=
    hRows.2.2.2.2.1
  have hCov:=receiver_weighted_variance_cost hK ha.1 hSigma hRadiusPair.2.1
    nuR bR hCenterBound hVar hSum
  have hClock:=remainder_clock_payment hK hCpair hSigma hGamma hD ha.1 hPairCost hCov
  exact ⟨hModel,hRows.2.1,hRows.2.2.1,hRows.2.2.2.1,hSum,hRadiusPair.1,
    hRadiusPair.2.1,hRows.2.2.2.2.2.2,hRadiusPair.2.2.1,hRadiusPair.2.2.2,
    hPairCost,hCov,hClock⟩

end EulerLean.Patch.OutgoingSharpStagePaymentHelper


namespace EulerLean.Patch.OutgoingSharpStagePaymentHelper
open Set Filter MeasureTheory Euler CorrectedEnergyStatic CanonicalSpatialRescaling
open scoped ENNReal

/-- Original transport derives probabilities/first moments before the actual Taylor geometry. -/
private theorem original_macro_geometry_at {T q L δ tin rn Rpair:ℝ}
    (hT:0<T) (hT1:T≤1) (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64)
    (hSmall:136*Scales.h L^Scales.beta q<δ)
    {nPrev N:ℕ} (hnN:nPrev+1≤N) (htin:tin∈Icc (0:ℝ) T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {Xflow Yflow:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) Xflow Yflow)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ Xflow) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀i,Flow.ExactTransportOn T (μ k i) (μ₀ k i) Xflow)
    (hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N Vortex.ConfigurationField.strength μ₀)
    (h1:∀k≤N,∀i,MemLp (μ₀ k i) 1 volume)
    (hTop:∀k≤N,∀i,MemLp (μ₀ k i) ⊤ volume)
    (hpos:∀k≤N,∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ k i y)
    (hmass:∀k≤N,∀i,(∫y:Plane,μ₀ k i y)=1)
    (hCS:∀i,HasCompactSupport (μ₀ (nPrev+1) i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ (nPrev+1) i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hcarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L k:Plane))
        (δ*Scales.R L k)→μ k i t y=0)
    (hRpair:0<Rpair) (hRrn:Rpair<3*rn/4)
    (hMargin:3*(Scales.d q L (nPrev+1)*rn)≤δ*Scales.R L (nPrev+1))
    (t:ℝ) (ht:t∈Icc tin T) (X:Plane)
    (hX:X∈Metric.closedBall
      (TransportedCanonicalReference.reference T Ω t+(Scales.R L nPrev:Plane))
        (2*δ*Scales.R L nPrev)):
    let dR:=Scales.d q L nPrev
    let sigma:=Scales.d q L (nPrev+1)/dR
    let rSup:=sigma*(Rpair/2)
    let b:=dR⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω
      (Scales.Gamma q L (nPrev+1)) (μ (nPrev+1)) tin t
    let D:=‖dR⁻¹ • X-b‖
    ∀i,MemLp (μ (nPrev+1) i t) 1 volume ∧ MemLp (μ (nPrev+1) i t) ⊤ volume ∧
      (∀ᵐy∂(volume:Measure Plane),0≤μ (nPrev+1) i t y) ∧ (∫y:Plane,μ (nPrev+1) i t y)=1 ∧
      Integrable (fun y:Plane=>μ (nPrev+1) i t y • y) volume ∧
      Integrable (fun y:Plane=>density dR 1 (μ (nPrev+1) i t) y • y) volume ∧
      0<rSup ∧ 0<D ∧
      ‖center (density dR 1 (μ (nPrev+1) i t))-b‖≤D/2 ∧ 8*rSup≤D:=by
  dsimp only
  let n:=nPrev+1
  let dD:=Scales.d q L n
  let dR:=Scales.d q L nPrev
  let rPhys:=dD*(Rpair/2)
  let Z:=TransportedCanonicalReference.reference T Ω
  let cext:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin
  have ht0:t∈Icc (0:ℝ) T:=⟨htin.1.trans ht.1,ht.2⟩
  have hdR:0<dR:=Scales.d_pos q L nPrev
  have hdD:0<dD:=Scales.d_pos q L n
  have hrPhys:0<rPhys:=mul_pos hdD (half_pos hRpair)
  have hPhysical:8*rPhys≤δ*Scales.R L n:=by
    have hh:=mul_lt_mul_of_pos_left hRrn hdD
    dsimp only [rPhys]
    linarith only [hh,hMargin]
  have hExterior:=HierarchyExteriorReferenceConfinementC1.bound hT hT1 hq hL hScale hδ hδmax hSmall
    hnN htin hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ hcarrier
  have hB:cext t∈Metric.closedBall (Z t+(Scales.R L n:Plane)) (2*δ*Scales.R L n):=
    Metric.ball_subset_closedBall ((hExterior t ht).2)
  have hRad:Scales.R L n≤Scales.R L nPrev/8:=
    StoppedHierarchySeparation.finer_radius_le_eighth hL (Nat.lt_succ_self nPrev)
  have hNormalize:rPhys/dR=(Scales.d q L n/dR)*(Rpair/2):=by dsimp only [rPhys];ring
  intro i
  have hp:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht0)
    (htr n hnN i t ht0) (memLp_one_iff_integrable.mp (h1 n hnN i)) (hpos n hnN i)
  have hCurrent1:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow
    (htr n hnN i) (h1 n hnN i) t ht0).1
  have hCurrentTop:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow
    (htr n hnN i) (hTop n hnN i) t ht0).1
  have hMass:(∫y:Plane,μ n i t y)=1:=hp.2.2.trans (hmass n hnN i)
  have hCent:=SourceProbabilityCentroidBall.centroid_mem_closedBall hCurrent1 hCurrentTop hp.2.1
    hMass (mul_nonneg hδ.le (Scales.R_pos L n).le) (hcarrier t ht0 n hnN i)
  have hFirstR:=SpatialDensityMoments.first_moment hdR hCent.1
  have hGeometry:=macro_taylor_geometry hδ.le hδmax (Scales.R_pos L nPrev)
    (Scales.R_pos L n).le hRad hdR hrPhys hPhysical (Z t) X (cext t)
    (center (μ n i t)) hX hB hCent.2.2
  refine ⟨hCurrent1,hCurrentTop,hp.2.1,hMass,hCent.1,hFirstR.1,?_,?_,?_,?_⟩
  · simpa only [hNormalize] using hGeometry.1
  · exact hGeometry.2.1
  · rw [hFirstR.2]
    exact hGeometry.2.2.1
  · simpa only [hNormalize] using hGeometry.2.2.2

end EulerLean.Patch.OutgoingSharpStagePaymentHelper


namespace EulerLean.Patch.OutgoingSharpStagePaymentHelper
open Set Filter MeasureTheory Euler CorrectedEnergyStatic CanonicalSpatialRescaling
open Vortex ConfigurationField GeneralPairs SignedMoment KernelGradient RemoteGradient
open HierarchyOutgoingPairReceiverModelHelper ActualFourProbabilityPostQuadraticRemainder
open scoped ENNReal

/-- Literal entire public337 output, used ONLY as a retained conclusion. -/
private def SharpFourData (μ:Fin 4→Plane→ℝ) (r:ℝ) (b x:Plane) (Γ:ℝ):Prop:=
    let c:=fun i=>center (μ i)
    let Y:=fun i=>c i-b
    let X:=x-b
    let D:=‖X‖
    let ω:=ClusterEnergy.vorticity (fun i=>Γ*strength i) μ
    let I:=∫y:Plane,ω y • y
    let P:=antiLinear (-2*Complex.I*star I/(star X)^3)
    let M:=∫y:Plane,ω y • (y-b)^2
    let Mp:=Γ • (∑i:Fin 4,strength i • (Y i)^2)
    let C:=fun i=>∫y:Plane,μ i y • (y-c i)^2
    let B:=‖d₁ Y‖*(‖m₁ Y‖+‖d₁ Y‖)^2+‖d₂ Y‖*(‖m₂ Y‖+‖d₂ Y‖)^2
    (
    (∀i,Integrable (fun y:Plane=>μ i y • (y-b)^2) volume ∧
      Integrable (fun y:Plane=>μ i y • (y-c i)^2) volume ∧
      Integrable (fun y:Plane=>μ i y*‖y-c i‖^2) volume) ∧
    Integrable ω volume ∧ MemLp ω ⊤ volume ∧
    Integrable (fun y:Plane=>ω y • y) volume ∧
    Integrable (fun y:Plane=>ω y • kernel (x-y)) volume ∧
    Integrable (fun y:Plane=>ω y • gradient (x-y)) volume ∧
    HasFDerivAt (canonicalVelocity ω) (∫y:Plane,ω y • gradient (x-y)) x ∧
    (∫y:Plane,ω y)=0 ∧ I=Γ • signedImpulse Y ∧
    Integrable (fun y:Plane=>ω y • tensor (y-b) (y-b)) volume ∧
    Integrable (fun y:Plane=>ω y • (y-b)^2) volume ∧
    (ComplexMomentTensor.tensorMoment ω b Complex.I).re=(ComplexMomentTensor.tensorMoment ω b 1).im ∧
    momentCoefficient (ComplexMomentTensor.tensorMoment ω b)=star M ∧
    M=Mp+Γ • ((C 0-C 2)+(C 1-C 3)) ∧ ‖M-Mp‖≤|Γ| *(∑i:Fin 4,variance (μ i)) ∧
    ‖thirdContraction X (ComplexMomentTensor.tensorMoment ω b)-
      thirdContraction X (Γ • secondMoment Y)‖=3*‖M-Mp‖/D^4 ∧
    ‖fderiv ℝ (canonicalVelocity ω) x-(P+thirdContraction X (ComplexMomentTensor.tensorMoment ω b))‖≤
      |Γ| *(1411*(∑i:Fin 4,variance (μ i))/D^4+192*B/D^5)
    ) ∧
    let F := fun y : Plane => taylorRemainderCoefficient X (y-b)
    (∀ i, ProbabilityAverageData (μ i) r x b) ∧
    Integrable (fun y : Plane => ω y • F y) volume ∧
    (∫ y : Plane, ω y • F y) = ∑ i : Fin 4, (Γ*strength i) • (∫ y : Plane, μ i y • F y) ∧
    fderiv ℝ (canonicalVelocity ω) x-
      (P+thirdContraction X (ComplexMomentTensor.tensorMoment ω b)) =
        antiLinear (∫ y : Plane, ω y • F y) ∧
    ‖fderiv ℝ (canonicalVelocity ω) x-
      (P+thirdContraction X (ComplexMomentTensor.tensorMoment ω b))‖ ≤
      |Γ| *(192*B+1024*(∑ i : Fin 4, (‖Y i‖+r)*variance (μ i)))/D^5

/-- The SAME actual outgoing packet, sharp field packet and paid remainder. -/
def ReceiverSharpStageData (T q L δ tin K Cmom Cpair Rpair Cabs E a:ℝ)
    (nPrev:ℕ) (Ω:ℝ→Plane→ℝ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ)
    (u:ℝ→VortexState) (qrot:Circle) (X:Plane):Prop:=
  let n:=nPrev+1
  let dR:=Scales.d q L nPrev
  let sigma:=Scales.d q L n/dR
  let gamma:=Scales.Gamma q L n/Scales.Gamma q L nPrev
  let r:=Scales.timeRatio q L nPrev
  let sR:=r*a
  let vSpeed:=gamma/sigma
  let t:=SourceNormalizationJetsC1.time tin (Scales.tau q L n) a
  let nuR:=fun i=>density dR 1 (μ n i t)
  let bR:=dR⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin t
  let xR:=dR⁻¹ • X
  let rSup:=sigma*(Rpair/2)
  let D:=‖xR-bR‖
  let omega:=ClusterEnergy.vorticity (fun i=>gamma*strength i) nuR
  let I:=∫y:Plane,omega y • y
  let P:=antiLinear (-2*Complex.I*star I/(star (xR-bR))^3)
  let Q:=thirdContraction (xR-bR) (ComplexMomentTensor.tensorMoment omega bR)
  ReceiverSharpCostData T q L δ tin K Cmom Cpair Rpair E a nPrev Ω μ u qrot X ∧
  0<rSup ∧ 0<D ∧
  (∀i,‖center (nuR i)-bR‖≤D/2) ∧ 8*rSup≤D ∧
  SharpFourData nuR rSup bR xR gamma ∧
  ‖fderiv ℝ (canonicalVelocity omega) xR-(P+Q)‖/(gamma^2/D^4)≤
    Cabs*(sigma+vSpeed*sR)/D*((r+sR)+r*(Scales.eta q L n)^2)

private theorem sharp_stage_at {T q L δ tin K Cmom Cpair Rpair E a:ℝ} {nPrev:ℕ}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (u:ℝ→VortexState) (qrot:Circle) (X:Plane)
    (hCosts:ReceiverSharpCostData T q L δ tin K Cmom Cpair Rpair E a nPrev Ω μ u qrot X)
    (hD:
      let dR:=Scales.d q L nPrev
      let t:=SourceNormalizationJetsC1.time tin (Scales.tau q L (nPrev+1)) a
      let bR:=dR⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω
        (Scales.Gamma q L (nPrev+1)) (μ (nPrev+1)) tin t
      0<‖dR⁻¹ • X-bR‖)
    (hSize:
      let dR:=Scales.d q L nPrev
      let t:=SourceNormalizationJetsC1.time tin (Scales.tau q L (nPrev+1)) a
      let bR:=dR⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω
        (Scales.Gamma q L (nPrev+1)) (μ (nPrev+1)) tin t
      ∀i,‖center (density dR 1 (μ (nPrev+1) i t))-bR‖≤‖dR⁻¹ • X-bR‖/2)
    (hFar:
      let dR:=Scales.d q L nPrev
      let t:=SourceNormalizationJetsC1.time tin (Scales.tau q L (nPrev+1)) a
      let bR:=dR⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω
        (Scales.Gamma q L (nPrev+1)) (μ (nPrev+1)) tin t
      8*((Scales.d q L (nPrev+1)/dR)*(Rpair/2))≤‖dR⁻¹ • X-bR‖):
    ReceiverSharpStageData T q L δ tin K Cmom Cpair Rpair
      (19200*K^2+2048*Cpair*(5*K+1)) E a nPrev Ω μ u qrot X:=by
  let n:=nPrev+1
  let dR:=Scales.d q L nPrev
  let sigma:=Scales.d q L n/dR
  let gamma:=Scales.Gamma q L n/Scales.Gamma q L nPrev
  let t:=SourceNormalizationJetsC1.time tin (Scales.tau q L n) a
  let nuR:=fun i=>density dR 1 (μ n i t)
  let yR:=fun i=>center (nuR i)
  let bR:=dR⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin t
  let xR:=dR⁻¹ • X
  have hGamma:0<gamma:=div_pos (Scales.Gamma_pos q L n) (Scales.Gamma_pos q L nPrev)
  have hrSup:0<sigma*(Rpair/2):=hCosts.2.2.2.2.2.1
  have hProb:=hCosts.2.2.1
  have hCarrier:=hCosts.2.2.2.2.2.2.2.1
  have hSharp:=ActualFourProbabilityPostQuadraticRemainder.sharp_density_at_point
    (fun i=>(hProb i).2.1) (fun i=>(hProb i).2.2.1) (fun i=>(hProb i).2.2.2)
    hrSup hCarrier bR xR hD hSize hFar gamma
  have hShiftD1:d₁ (fun i=>yR i-bR)=d₁ yR:=by dsimp only [d₁];ring
  have hShiftD2:d₂ (fun i=>yR i-bR)=d₂ yR:=by dsimp only [d₂];ring
  have hShiftM1:m₁ (fun i=>yR i-bR)=m₁ yR-bR:=by dsimp only [m₁];ring
  have hShiftM2:m₂ (fun i=>yR i-bR)=m₂ yR-bR:=by dsimp only [m₂];ring
  have hRaw:=hSharp.2.2.2.2.2
  change ‖fderiv ℝ (canonicalVelocity (ClusterEnergy.vorticity (fun i=>gamma*strength i) nuR)) xR-
      (antiLinear (-2*Complex.I*star (∫y:Plane,ClusterEnergy.vorticity (fun i=>gamma*strength i) nuR y • y)/
        (star (xR-bR))^3)+thirdContraction (xR-bR)
          (ComplexMomentTensor.tensorMoment (ClusterEnergy.vorticity (fun i=>gamma*strength i) nuR) bR))‖≤_
    at hRaw
  rw [hShiftD1,hShiftD2,hShiftM1,hShiftM2,abs_of_pos hGamma] at hRaw
  have hClock:=hCosts.2.2.2.2.2.2.2.2.2.2.2.2
  have hRatio:Scales.timeRatio q L nPrev=sigma^2/gamma:=hCosts.1.2.2.2.2.2.1
  rw [←hRatio] at hClock
  let B:=‖d₁ yR‖*(‖m₁ yR-bR‖+‖d₁ yR‖)^2+‖d₂ yR‖*(‖m₂ yR-bR‖+‖d₂ yR‖)^2
  let V:=∑i:Fin 4,(‖yR i-bR‖+sigma*(Rpair/2))*variance (nuR i)
  change _≤gamma*(192*B+1024*V)/‖xR-bR‖^5 at hRaw
  change ((gamma/‖xR-bR‖^5)*(192*B+1024*V))/(gamma^2/‖xR-bR‖^4)≤
    (19200*K^2+2048*Cpair*(5*K+1))*(sigma+(gamma/sigma)*(Scales.timeRatio q L nPrev*a))/
      ‖xR-bR‖*((Scales.timeRatio q L nPrev+Scales.timeRatio q L nPrev*a)+
        Scales.timeRatio q L nPrev*(Scales.eta q L n)^2) at hClock
  have hRawPaid:=hRaw.trans_eq (show gamma*(192*B+1024*V)/‖xR-bR‖^5=
      (gamma/‖xR-bR‖^5)*(192*B+1024*V) by ring)
  refine ⟨hCosts,hrSup,hD,hSize,hFar,hSharp,?_⟩
  exact (div_le_div_of_nonneg_right hRawPaid (by positivity)).trans hClock

end EulerLean.Patch.OutgoingSharpStagePaymentHelper


namespace EulerLean.Patch.OutgoingSharpStagePaymentHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 SignedMoment
open HierarchyOutgoingPairImpulseRateC1 HierarchyOutgoingPairComplexMomentC1
open HierarchyOutgoingPairTensorMomentHelper HierarchyOutgoingPairReceiverModelHelper
open scoped ENNReal Topology

/-! Final continuation of the preserved provisional milestones: the released
public sharp field adapter is proved above and the ONE-parent ordinary factory
below now retains the complete367 packet before the actual paid query. -/
theorem exists_constants {rn ap Cinit : ℝ} (hrn : 0<rn) (hap : 0<ap)
    (hapmax : ap≤1/2) (hrnmax : rn≤ap/64) (hCinit : 0≤Cinit) :
    ∃ Rpair>0, Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃ δPair>0, δPair≤1 ∧ ∃ ηPair>0, ηPair<1 ∧ ηPair<Rpair ∧ ∃ Cpair≥1,
      ∀ (K c:ℝ),16≤K→0<c→c≤1/4→∃Cstar≥1,
      let Cmom:=(6*K+10)*Cstar+2*Cpair
      let Cabs:=19200*K^2+2048*Cpair*(5*K+1)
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
      (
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
      ReceiverUnitModelData T q L δ nPrev Ω μ tin K Cmom E v u qrot
      ) ∧
    ∀nPrev:ℕ,n=nPrev+1→∀v∈Icc (0:ℝ) S,∀Xobs:Plane,
      Xobs∈Metric.closedBall
        (TransportedCanonicalReference.reference T Ω (time tin τ v)+(Scales.R L nPrev:Plane))
        (2*δ*Scales.R L nPrev)→
      ReceiverSharpStageData T q L δ tin K Cmom Cpair Rpair Cabs E v nPrev Ω μ u qrot Xobs :=by
  obtain ⟨Rpair,hR,hRr,hRl,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,hFactory⟩:=
    HierarchyOutgoingPairReceiverModelHelper.exists_constants hrn hap hapmax hrnmax hCinit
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
  intro nPrev hn v hv Xobs hXobs
  subst n
  have hTinT:tin∈Icc (0:ℝ) T:=⟨htin,
    (le_add_of_nonneg_right (mul_nonneg (Scales.tau_pos q L (nPrev+1)).le hS.le)).trans hEnd⟩
  have htStage:time tin (Scales.tau q L (nPrev+1)) v∈Icc tin T:=by
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (Scales.tau_pos q L (nPrev+1)).le hv.1)
    · exact (add_le_add_right
        (mul_le_mul_of_nonneg_left hv.2 (Scales.tau_pos q L (nPrev+1)).le) tin).trans hEnd
  have hPhysicalGeometry:=original_macro_geometry_at hT hT1 hq hL hScale hδ hδmax hSmall hnN hTinT
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass (hCS (nPrev+1) hnN)
    (hμ (nPrev+1) hnN) hcarrier hR hRr hrmax (time tin (Scales.tau q L (nPrev+1)) v)
    htStage Xobs hXobs
  have hD:=(hPhysicalGeometry 0).2.2.2.2.2.2.2.1
  have hSize:=fun i=>(hPhysicalGeometry i).2.2.2.2.2.2.2.2.1
  have hFar:=(hPhysicalGeometry 0).2.2.2.2.2.2.2.2.2
  have hModel:=hOld.2 nPrev rfl v hv
  have hMain:=hOld.1.1
  have hBounds:=hMain.2.2.1
  have hGrowth:=hMain.2.2.2.2.2.2.2.2.2.2.1
  have hGeometry:=hMain.2.2.2.2.2.2.2.2.2.2.2.1 v hv
  have hRadius:Rpair≤ap/64:=by linarith only [hRl]
  have hActualGeometry:
      let y:=fun i=>center (SourceNormalizationExteriorC1.components tin
        (Scales.tau q L (nPrev+1)) (Scales.d q L (nPrev+1)) (μ (nPrev+1)) i v)
      (ap<‖GeneralPairs.d₁ y‖ ∧ ‖GeneralPairs.d₁ y‖≤2) ∧
      (ap<‖GeneralPairs.d₂ y‖ ∧ ‖GeneralPairs.d₂ y‖≤2) ∧
      ‖GeneralPairs.q y‖≤7*(K+v):=
    ⟨⟨hGeometry.2.1.1,hGeometry.2.1.2.le⟩,
      ⟨hGeometry.2.2.1.1,hGeometry.2.2.1.2.le⟩,hGeometry.2.2.2.2.1.le⟩
  have hOrbit:=hu v (ha.trans_le hv.1)
  have hCosts:=actual_receiver_costs_at u qrot hModel hBounds hR hapmax hRadius hv hK
    (zero_le_one.trans hCpair) (zero_le_one.trans hCstar) hGrowthSmall hOrbit.2 hOrbit.1
    (hGrowth v hv).2 hActualGeometry Xobs hD
  exact sharp_stage_at u qrot Xobs hCosts hD hSize hFar

end EulerLean.Patch.OutgoingSharpStagePaymentHelper

namespace EulerLean.Patch.OutgoingSharpStagePaymentHelper
open Set Filter MeasureTheory Euler Vortex ConfigurationField GeneralPairs CorrectedEnergyStatic SourceNormalizationJetsC1
open HierarchyOutgoingPairReceiverModelHelper
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

/-- Sharp post-quadratic remainder of the actual donor on the same matched
stage as the signed-moment comparison. The Taylor ball and support margins
are proved from original transport and the two material macroballs. -/
theorem sharp_on_matched_stage {q L B T δ tin S rn ap Rpair Cpair Cgrow K E a C₀ : ℝ}
    {N k : ℕ} {hq₀ : 1 < q} (hnN : k+1 ≤ N) (hT : 0 < T) (hT1 : T ≤ 1)
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hSmall : 136*Scales.h L^Scales.beta q < δ)
    (htin : 0 ≤ tin) (hEnd : tin+Scales.tau q L (k+1)*S ≤ T)
    (hK : 16 ≤ K) (hCg : 1 ≤ Cgrow) (hCp : 0 ≤ Cpair)
    (hEta : (Scales.eta q L (k+1))^2 ≤ E)
    (hGrowthSmall : Cgrow*(E+HierarchyRemoteClockCapsC1.clockCap q L (k+1)*S) ≤ 1/8)
    (hR : 0 < Rpair) (hRrn : Rpair < 3*rn/4) (hRap : Rpair ≤ ap/64) (hap : ap ≤ 1/2)
    (hMargin : 3*(Scales.d q L (k+1)*rn) ≤ δ*Scales.R L (k+1))
    (ha : a < 0) (u : ℝ → VortexState)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    (p : Parameters q L B N)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ : ℝ) (rot : Circle) :
    let n := k+1
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let Z := TransportedCanonicalReference.reference T Ω
    let Cmom := (6*K+10)*Cgrow+2*Cpair
    let Cabs := 19200*K^2+2048*Cpair*(5*K+1)
    MatchedTriggeredOutgoingImpulse.OutgoingStageData q L T tin S rn ap Rpair Cpair Cgrow K E N n Ω μ u rot →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L j : Plane)) (δ*Scales.R L j) → μ j i t x=0) →
    ∀ v ∈ Icc (0:ℝ) S, ∀ X ∈ Metric.closedBall (Z (time tin (Scales.tau q L n) v)+(Scales.R L k : Plane))
      (2*δ*Scales.R L k), ReceiverSharpStageData T q L δ tin K Cmom Cpair Rpair Cabs E v k Ω μ u rot X := by
  dsimp only
  intro hStage hMacro v hv X hX
  let n := k+1
  let Ω := (e ψ).vorticity
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let τ := Scales.tau q L n
  let t := time tin τ v
  have hModel := model_on_matched_stage hnN hT1 htin hEnd hK hCg hCp hEta ha u hSource p he ψ rot
    hStage (fun t ht i => hMacro t ht n hnN i) v hv
  obtain ⟨hFlow,hTr,hΩ1,hΩTop,hInit,hTags,hProps,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hFlowT := hFlow.restrict hT.le hT1
  have ht : t ∈ Icc tin T := ⟨le_add_of_nonneg_right (mul_nonneg (Scales.tau_pos q L n).le hv.1),
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 (Scales.tau_pos q L n).le)).trans hEnd⟩
  have hGeom := original_macro_geometry_at hT hT1 hq hL hScale hδ hδmax hSmall hnN
    ⟨htin,ht.1.trans ht.2⟩ hFlowT (hTr.restrict hT1) hΩ1 hΩTop μ μ₀
    (fun j _ i => (hTags j i).restrict hT1) (Eventually.of_forall (congrFun hInit))
    (fun j hj i => (hProps j hj i).1) (fun j hj i => (hProps j hj i).2.1)
    (fun j hj i => (hProps j hj i).2.2.1) (fun j hj i => (hProps j hj i).2.2.2.1)
    (fun i => (hProps n hnN i).2.2.2.2.1)
    (fun i => IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hProps n hnN i).2.2.2.2.2 hT1)
    hMacro hR hRrn hMargin t ht X hX
  have hD := (hGeom 0).2.2.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,hAll,_,_,_,_,_,_,_,hGrow,hPair,_⟩ := hStage
  have hg := hPair v hv
  have hOrbit := hSource.1 v (ha.trans_le hv.1)
  have hCosts := actual_receiver_costs_at u rot hModel hAll hR hap hRap hv hK hCp
    (zero_le_one.trans hCg) hGrowthSmall hOrbit.2 hOrbit.1 (hGrow v hv).2
    ⟨⟨hg.2.1.1,hg.2.1.2.le⟩,⟨hg.2.2.1.1,hg.2.2.1.2.le⟩,hg.2.2.2.2.1.le⟩ X hD
  exact sharp_stage_at u rot X hCosts hD (fun i => (hGeom i).2.2.2.2.2.2.2.2.1)
    (hGeom 0).2.2.2.2.2.2.2.2.2

end EulerLean.Patch.OutgoingSharpStagePaymentHelper
