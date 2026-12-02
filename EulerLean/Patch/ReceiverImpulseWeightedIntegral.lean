import EulerLean.Patch.ReceiverFineWeightedIntegral
import EulerLean.Patch.ActualReceiverCenteredPaths
import EulerLean.Foundation.LogDistanceAC
import EulerLean.Foundation.InteriorRightSlopeIntegral

/-! Genuine same-history scaled-offset rate and integration, before
joining the actual fine and coarse weighted rows. No assigned impulse
rate or desired comparison certificate is an ordinary input. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverImpulseWeightedIntegral
open Set Filter MeasureTheory Euler Vortex FullChartSmooth Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCommonLowerJetsC1
open ReceiverFineWeightedIntegral WeightedWienerSpace CircularMultiplier CurrentWeightedDifferenceIntegral
open HierarchyMatchedLowerMeanBallDerivativesC1 HierarchyMatchedLowerCenteredFieldC1
open HierarchyQuietSelectedCoarseSlopeC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedAlignedMeanC1 SelectedFineUpperOffsetAffineHelper ActivatedLargerObserverTailBounds
open scoped Topology

def actualImpulse (q L te : ℝ) (n : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (s : ℝ) : Plane :=
  (positionRatio q L n)⁻¹ •
    ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (time te (tau q L n) s)).2.2-
      (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (time te (tau q L n) s)).2.2)

private theorem actual_ac {q L te T S : ℝ} {n : ℕ}
    {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    (hClosed : ClosedParameterData q L T n μ Φ)
    (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : time te (tau q L n) S ≤ T) :
    AbsolutelyContinuousOnInterval (actualImpulse q L te n μ Φ) 0 S := by
  let D := fun t => actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
    actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t
  have hτ := tau_pos q L n
  have hT : 0 ≤ T := (add_nonneg hte (mul_nonneg hτ.le hS)).trans hEnd
  have hteEnd : te ≤ te+tau q L n*S := le_add_of_nonneg_right (mul_nonneg hτ.le hS)
  have hPrefix := (hClosed (Fin.last n)).2.1.mono
    (show uIcc te (te+tau q L n*S) ⊆ uIcc (0:ℝ) T by
      rw [uIcc_of_le hteEnd,uIcc_of_le hT]
      exact Icc_subset_Icc hte hEnd)
  have hShift : AbsolutelyContinuousOnInterval (fun t => D (te+t)) 0 (tau q L n*S) := by
    apply Flow.RestartedIntervalFlow.absolutelyContinuous_precomp_add
    simpa only [add_zero,D,Fin.val_last] using hPrefix
  have hMul := ACTimeScaling.precomp_positive_mul (f:=fun t=>D (te+t))
    (a:=0) (b:=S) hτ (by simpa only [mul_zero] using hShift)
  let P : FullChartSmooth.Parameters →L[ℝ] Plane :=
    (ContinuousLinearMap.snd ℝ ℝ Plane).comp (ContinuousLinearMap.snd ℝ (ℝ×ℝ×ℝ) (ℝ×Plane))
  have hP := Flow.absolutelyContinuousOnInterval_continuousLinearMap hMul P
  exact hP.const_smul (positionRatio q L n)⁻¹

private theorem actual_jet {q L T te s : ℝ} {n N : ℕ}
    {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    (hJets : ActualParameterJetsData q L T n N Ω μ Φ)
    (ht : time te (tau q L n) s ∈ Ioo (0:ℝ) T) :
    HasDerivAt (actualImpulse q L te n μ Φ) (deriv (actualImpulse q L te n μ Φ) s) s := by
  have hj := ActualCoarseParameterDifferenceIntegral.observed_jet hJets (Fin.last n) ht
  have hx := HasDerivAt.const_smul ((positionRatio q L n)⁻¹) hj.snd.snd
  exact hx.differentiableAt.hasDerivAt

/-- Original AC and actual Euler/chart jets give genuine vector L1
BEFORE every closed-prefix impulse integral, retaining its real entry. -/
private theorem integral_data {q L T te S : ℝ} {n N : ℕ}
    {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    (hClosed : ClosedParameterData q L T n μ Φ)
    (hJets : ActualParameterJetsData q L T n N Ω μ Φ)
    (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : time te (tau q L n) S ≤ T) :
    let X := actualImpulse q L te n μ Φ
    AbsolutelyContinuousOnInterval X 0 S ∧ IntegrableOn (deriv X) (Icc 0 S) ∧
    (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt X (deriv X s) s) ∧
    ∀ s ∈ Icc (0:ℝ) S, X s=X 0+∫ z in 0..s,deriv X z ∧
      ‖X s‖ ≤ ‖X 0‖+∫ z in 0..s,‖deriv X z‖ := by
  dsimp only
  have hX := actual_ac hClosed hte hS hEnd
  have hD : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),
      HasDerivAt (actualImpulse q L te n μ Φ) (deriv (actualImpulse q L te n μ Φ) s) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    apply actual_jet hJets
    have hτ := tau_pos q L n
    exact ⟨lt_add_of_le_of_pos hte (mul_pos hτ hs.1),
      by
        dsimp only [time] at hEnd ⊢
        linarith only [hEnd,mul_lt_mul_of_pos_left hs.2 hτ]⟩
  have hI := FinitePlaneACIntegralEquation.plane_integrable hS hX hD
  have hEq := PlanarACIntegralEquation.eq_integral hS hX hI hD
  refine ⟨hX,hI,hD,?_⟩
  intro s hs
  refine ⟨hEq s hs,?_⟩
  calc
    _ ≤ ‖actualImpulse q L te n μ Φ 0‖+‖∫ z in 0..s,deriv (actualImpulse q L te n μ Φ) z‖ :=
      (hEq s hs).symm ▸ norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hs.1)

/-- The literal public259 payment in the actual receiver clock. -/
def numericalPrice (q L te S κ Λ Cy Cevt Cc Cv : ℝ) (n : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (aRate P : ℝ → ℝ) (s : ℝ) : ℝ :=
  let A := tau q L n*h L^beta q
  let p := positionRatio q L n
  let H := te/tau q L n+S
  let w := CurrentWeightedDifferenceIntegral.weight aRate s
  let t := time te (tau q L n) s
  (32*A+P s)*(w*‖actualImpulse q L te n μ Φ s‖)+
    (135168*A*(5+4*Cy)*Cevt*p^2*H+(368640+12288*Cy)*A)*
      (w*coordinateMaximum q L κ Λ μ n Φ G t)+
    2048*Cc*A*(w*‖actualDifference q L te n μ Φ s‖)+
    (w*P s)*(Cevt*p^2*H+64)+w*(2048*Cv*p^2*(eta q L n)^2)

/-- Actual128 gives the vector jet; public259 pays that same jet.
The physical tail majorant is arbitrary and verified, allowing both
original outgoing and preliminary compact adjacent suppliers. -/
theorem integrals_from_query
    {q L δ rn T te S κ Λ τStar Cproj Cy Cphase Ccompare Cscaled Cevt Cc Cv : ℝ}
    {n N : ℕ} {aRate P : ℝ → ℝ}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*alpha q*L)
    (hCy : 0 ≤ Cy) (hEvt : 0 ≤ Cevt) (hCv : 0 ≤ Cv)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (hClosed : ClosedParameterData q L T n μ Φ)
    (hJets : ActualParameterJetsData q L T n N Ω μ Φ)
    (hMean : MeanBallDerivativeData q L T κ Λ τStar ConfigurationField.strength μ n G)
    (hCentered : CenteredLowerFieldData q L T κ Λ τStar Cproj ConfigurationField.strength μ n G)
    (hActual : ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hFine : FineConfigurationData Cc q L T n μ Φ)
    (hRows : ActualReceiverCenteredPaths.ChartRows q L T n μ (Φ (Fin.last n)))
    (hScaled : ScaledQueryData q L 0 (T/tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)))
    (hSharp : SelectedSharpFinePatchData q L rn T n N Ω μ)
    (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : time te (tau q L n) S ≤ T)
    (hClock : ∀ s ∈ Ioo (0:ℝ) S,∀ j : Fin n,time te (tau q L n) s/tau q L j ≤ τStar)
    (hUpper : ∀ s ∈ Ioo (0:ℝ) S,∃ Z : Fin 2 → Plane,
      FineUpperOffsetData q L δ n (fun _=>N) μ (time te (tau q L n) s) Z (Φ (Fin.last n)))
    (hVar : ∀ s ∈ Ioo (0:ℝ) S,∀ h : Fin 2,
      (∑ i : Fin 4,variance (μ h n i (time te (tau q L n) s))) ≤ 8*Cv*(a q L n)^2)
    (hTail : ∀ s ∈ Ioo (0:ℝ) S,
      tailWeight q L (time te (tau q L n) s) N n (μ 0)+
        tailWeight q L (time te (tau q L n) s) N n (μ 1) ≤ P s) :
    let X := actualImpulse q L te n μ Φ
    AbsolutelyContinuousOnInterval X 0 S ∧ IntegrableOn (deriv X) (Icc 0 S) ∧
    (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt X (deriv X s) s) ∧
    (∀ s ∈ Icc (0:ℝ) S, X s=X 0+∫ z in 0..s,deriv X z ∧
      ‖X s‖ ≤ ‖X 0‖+∫ z in 0..s,‖deriv X z‖) ∧
    ∀ s ∈ Ioo (0:ℝ) S,CurrentWeightedDifferenceIntegral.weight aRate s*‖deriv X s‖ ≤
      numericalPrice q L te S κ Λ Cy Cevt Cc Cv n μ Φ G aRate P s := by
  dsimp only
  obtain ⟨hX,hI,hD,hInt⟩ := integral_data hClosed hJets hte hS hEnd
  refine ⟨hX,hI,hD,hInt,?_⟩
  intro s hs
  let t := time te (tau q L n) s
  have hτ := tau_pos q L n
  have ht : t ∈ Ioo (0:ℝ) T := by
    constructor
    · exact lt_add_of_le_of_pos hte (mul_pos hτ hs.1)
    · dsimp only [t,time] at hEnd ⊢
      linarith only [hEnd,mul_lt_mul_of_pos_left hs.2 hτ]
  have htC := Ioo_subset_Icc_self ht
  have hsC := Ioo_subset_Icc_self hs
  have hEta (j : Fin n) : eta q L j ≤ 1 :=
    (SourceEtaSmall.eta_le_etaStar hq (L_pos_of_log_eight_le hL).le j).trans
      (etaStar_le_one hq (L_pos_of_log_eight_le hL).le)
  have hPar (h : Fin 2) := (hRows t htC h).2
  obtain ⟨Z,hU⟩ := hUpper s hs
  obtain ⟨_,_,_,_,_,_,_,v,hv,hvEq,hNorm,_⟩ := ReceiverActualImpulseRow.at_query
    hq hL hScale hCy Ω μ Φ G hJets hMean hCentered hActual hEta ht (hClock s hs)
    (fun h=>(hPar h).1) (fun h=>(hPar h).2.1) (fun h=>(hPar h).2.2)
    hScaled Z hU hSharp (show time te (tau q L n) s=t from rfl)
  have hAge : t/tau q L n ≤ te/tau q L n+S := by
    dsimp only [t,time]
    rw [add_div,mul_div_cancel_left₀ s hτ.ne']
    exact add_le_add le_rfl hsC.2
  have hPrice := ReceiverImpulseNumericalPrice.with_majorant (tinObs:=te) (sObs:=s) (κ:=κ) (Λ:=Λ)
    hCy hEvt hCv (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩) htC hAge μ Φ G hFine Z hU (hVar s hs) (hTail s hs)
  have hDeriv : deriv (actualImpulse q L te n μ Φ) s=v := by
    exact hvEq
  simp only [one_mul] at hPrice
  have hPaid := mul_le_mul_of_nonneg_left (hNorm.trans hPrice)
    (show 0 ≤ CurrentWeightedDifferenceIntegral.weight aRate s from (Real.exp_pos _).le)
  rw [hDeriv]
  apply hPaid.trans_eq
  dsimp only [numericalPrice,actualImpulse,actualDifference,t]
  ring

/-- The existing scalar convolution controls a genuine vector row.
Only the two measure-zero endpoint values of the rate are cut off. -/
private theorem vector_weighted_constant {X : ℝ → Plane} {aRate : ℝ → ℝ} {S lam M : ℝ}
    (hS : 0 ≤ S) (hlam : 0 < lam) (hM : 0 ≤ M)
    (hX : AbsolutelyContinuousOnInterval X 0 S) (hI : IntegrableOn (deriv X) (Icc 0 S))
    (hD : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt X (deriv X s) s)
    (ha : IntegrableOn aRate (Icc 0 S))
    (hRate : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ aRate s)
    (hBound : ∀ s ∈ Ioo (0:ℝ) S,CurrentWeightedDifferenceIntegral.weight aRate s*‖deriv X s‖ ≤ M) :
    ∀ s ∈ Icc (0:ℝ) S,CurrentWeightedDifferenceIntegral.weight aRate s*‖X s‖ ≤ ‖X 0‖+4*M/lam := by
  let Y := (Ioo (0:ℝ) S).indicator (deriv X)
  have hY : IntegrableOn Y (Icc 0 S) := hI.indicator measurableSet_Ioo
  have hDY : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt X (Y s) s := by
    filter_upwards [hD,ae_restrict_mem measurableSet_Ioo] with s hs hm
    simpa only [Y,Set.indicator_of_mem hm] using hs
  have hBY (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) :
      CurrentWeightedDifferenceIntegral.weight aRate s*|‖Y s‖| ≤ M := by
    by_cases hm : s ∈ Ioo (0:ℝ) S
    · simpa only [Y,Set.indicator_of_mem hm,abs_norm] using hBound s hm
    · simpa only [Y,Set.indicator_of_notMem hm,norm_zero,abs_zero,mul_zero] using hM
  have hConv := ReceiverTriangularAbsorption.weighted_convolution hS hlam
    (show (0:ℝ) ≤ lam/4 by linarith only [hlam]) hM ha hY.norm hRate hBY
  have hEq := PlanarACIntegralEquation.eq_integral hS hX hY hDY
  intro s hs
  have hGain := (hConv s hs).2
  simp only [zero_mul,Real.exp_zero,one_mul] at hGain
  have hw0 : CurrentWeightedDifferenceIntegral.weight aRate 0=1 := by
    simp only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_same,neg_zero,Real.exp_zero]
  have hwr := ReceiverTriangularAbsorption.original_weight_ratio hS ha hRate ⟨le_rfl,hS⟩ hs hs.1
  rw [hw0,div_one,sub_zero] at hwr
  have hw1 : CurrentWeightedDifferenceIntegral.weight aRate s ≤ 1 :=
    hwr.trans (Real.exp_le_one_iff.mpr (by nlinarith only [hlam,hs.1]))
  have hw : 0 ≤ CurrentWeightedDifferenceIntegral.weight aRate s := (Real.exp_pos _).le
  have hNorm : ‖X s‖ ≤ ‖X 0‖+|∫ z in 0..s,‖Y z‖| := by
    calc
      _ ≤ ‖X 0‖+‖∫ z in 0..s,Y z‖ := (hEq s hs).symm ▸ norm_add_le _ _
      _ ≤ ‖X 0‖+∫ z in 0..s,‖Y z‖ :=
        add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hs.1)
      _ ≤ _ := add_le_add le_rfl (le_abs_self _)
  have hPay := mul_le_mul_of_nonneg_left hNorm hw
  have hInit := mul_le_mul_of_nonneg_right hw1 (norm_nonneg (X 0))
  nlinarith only [hPay,hInit,hGain]

/-- One uniform pointwise polynomial bound for the genuine effective
weight, by the primary exponential-series inequality. -/
private theorem polynomial_weight_bound {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    ∃ B > 0,∀ {S : ℝ},0 ≤ S → ∀ aRate : ℝ → ℝ,IntegrableOn aRate (Icc 0 S) →
    (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ aRate s) →
    ∀ s ∈ Icc (0:ℝ) S,CurrentWeightedDifferenceIntegral.weight aRate s*(1+s)^m ≤ B := by
  let l := lam/2
  have hl : 0 < l := half_pos hlam
  let B : ℝ := (m.factorial:ℝ)*Real.exp l/l^m
  have hFact : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  refine ⟨B,by dsimp only [B];positivity,?_⟩
  intro S hS aRate ha hRate s hs
  have hw0 : CurrentWeightedDifferenceIntegral.weight aRate 0=1 := by
    simp only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_same,neg_zero,Real.exp_zero]
  have hwr := ReceiverTriangularAbsorption.original_weight_ratio hS ha hRate ⟨le_rfl,hS⟩ hs hs.1
  rw [hw0,div_one,sub_zero] at hwr
  have hp := (div_le_iff₀ hFact).mp (Real.pow_div_factorial_le_exp (l*(1+s))
    (mul_nonneg hl.le (by linarith only [hs.1] : 0 ≤ 1+s)) m)
  rw [mul_pow] at hp
  have hExp : Real.exp (-l*s)*Real.exp (l*(1+s))=Real.exp l := by
    rw [←Real.exp_add]
    congr 1
    ring
  have hKernel : Real.exp (-l*s)*(1+s)^m ≤ B := by
    apply (le_div_iff₀ (pow_pos hl m)).mpr
    calc
      _ = Real.exp (-l*s)*(l^m*(1+s)^m) := by ring
      _ ≤ Real.exp (-l*s)*(Real.exp (l*(1+s))*(m.factorial:ℝ)) :=
        mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
      _ = (m.factorial:ℝ)*Real.exp l := by rw [←mul_assoc,hExp,mul_comm]
  exact (mul_le_mul_of_nonneg_right hwr (pow_nonneg (by linarith only [hs.1] : 0 ≤ 1+s) m)).trans hKernel

/-- Reuse the scalar convolution for an actual vector row, separating
constant feedback from the polynomial source and inherited physical age. -/
private theorem vector_weighted_polynomial {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    ∃ W > 0,∀ {X : ℝ → Plane} {aRate : ℝ → ℝ} {S M E s₀ : ℝ},
    0 ≤ S → 0 ≤ M → 0 ≤ E → 0 ≤ s₀ →
    AbsolutelyContinuousOnInterval X 0 S → IntegrableOn (deriv X) (Icc 0 S) →
    (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt X (deriv X s) s) →
    IntegrableOn aRate (Icc 0 S) →
    (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ aRate s) →
    (∀ s ∈ Ioo (0:ℝ) S,CurrentWeightedDifferenceIntegral.weight aRate s*‖deriv X s‖ ≤
      M+E*(CurrentWeightedDifferenceIntegral.weight aRate s*(1+s₀+s)^m)) →
    ∀ s ∈ Icc (0:ℝ) S,CurrentWeightedDifferenceIntegral.weight aRate s*‖X s‖ ≤
      ‖X 0‖+4*M/lam+E*(1+s₀)^m*W := by
  obtain ⟨B,hB,hPoly⟩ := polynomial_weight_bound hlam m
  refine ⟨4*B/lam,by positivity,?_⟩
  intro X aRate S M E s₀ hS hM hE hs₀ hX hI hD ha hRate hBound
  have hConst (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) :
      CurrentWeightedDifferenceIntegral.weight aRate s*‖deriv X s‖ ≤ M+E*(1+s₀)^m*B := by
    have hPow := pow_le_pow_left₀ (by linarith only [hs₀,hs.1] : 0 ≤ 1+s₀+s)
      (by nlinarith only [mul_nonneg hs₀ hs.1.le] : 1+s₀+s ≤ (1+s₀)*(1+s)) m
    rw [mul_pow] at hPow
    have hw : 0 ≤ CurrentWeightedDifferenceIntegral.weight aRate s := (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_left hPow hw
    have h2 := mul_le_mul_of_nonneg_left (hPoly hS aRate ha hRate s (Ioo_subset_Icc_self hs))
      (pow_nonneg (by linarith only [hs₀] : 0 ≤ 1+s₀) m)
    have hP : CurrentWeightedDifferenceIntegral.weight aRate s*(1+s₀+s)^m ≤ (1+s₀)^m*B := by
      nlinarith only [h1,h2]
    exact (hBound s hs).trans (by nlinarith only [mul_le_mul_of_nonneg_left hP hE])
  have hRow := vector_weighted_constant hS hlam (by positivity : 0 ≤ M+E*(1+s₀)^m*B)
    hX hI hD ha hRate hConst
  intro s hs
  exact (hRow s hs).trans_eq (by ring)

def impulseFeedback (A p Cy Cevt Cc H Xi F E : ℝ) : ℝ :=
  32*A*Xi+(135168*A*(5+4*Cy)*Cevt*p^2*H+(368640+12288*Cy)*A)*E+2048*Cc*A*F

def impulseSource (p Cevt Cv H η Xstop e : ℝ) : ℝ :=
  e*(Xstop+Cevt*p^2*H+64)+2048*Cv*p^2*η^2

private theorem numerical_caps {w A p Cy Cevt Cc Cv H η xi f d P poly e Xstop Xi F E : ℝ}
    (hw : 0 ≤ w) (hA : 0 ≤ A) (hy : 0 ≤ Cy) (hev : 0 ≤ Cevt) (hc : 0 ≤ Cc)
    (hv : 0 ≤ Cv) (hH : 0 ≤ H) (he : 0 ≤ e) (hxi : 0 ≤ xi) (hp : 1 ≤ poly)
    (hStop : xi ≤ Xstop) (hXi : w*xi ≤ Xi) (hF : w*f ≤ F) (hE : w*d ≤ E)
    (hTail : P ≤ e*poly) :
    (32*A+P)*(w*xi)+(135168*A*(5+4*Cy)*Cevt*p^2*H+(368640+12288*Cy)*A)*(w*d)+
      2048*Cc*A*(w*f)+(w*P)*(Cevt*p^2*H+64)+w*(2048*Cv*p^2*η^2) ≤
    impulseFeedback A p Cy Cevt Cc H Xi F E+impulseSource p Cevt Cv H η Xstop e*(w*poly) := by
  let b := Cevt*p^2*H+64
  have hb : 0 ≤ b := by dsimp only [b];positivity
  have hSource₀ : 0 ≤ xi+b := add_nonneg hxi hb
  have h1 := mul_le_mul_of_nonneg_left hXi (show 0 ≤ 32*A by positivity)
  have h2 := mul_le_mul_of_nonneg_left hE
    (show 0 ≤ 135168*A*(5+4*Cy)*Cevt*p^2*H+(368640+12288*Cy)*A by positivity)
  have h3 := mul_le_mul_of_nonneg_left hF (show 0 ≤ 2048*Cc*A by positivity)
  have h4 := mul_le_mul_of_nonneg_right hTail (mul_nonneg hw hSource₀)
  have h5 := mul_le_mul_of_nonneg_left hStop (show 0 ≤ e*(w*poly) from
    mul_nonneg he (mul_nonneg hw (zero_le_one.trans hp)))
  have h6 := mul_le_mul_of_nonneg_left hp (show 0 ≤ w*(2048*Cv*p^2*η^2) by positivity)
  dsimp only [impulseFeedback,impulseSource,b] at *
  nlinarith only [h1,h2,h3,h4,h5,h6]

/-- The material row supplied by integrals_from_query gives the weighted
impulse estimate with true entry, literal full age and separate polynomial
source. The caps are ordinary component maxima, not the conclusion. -/
theorem weighted_from_caps {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    ∃ W > 0,∀ {q L te S κ Λ Cy Cevt Cc Cv e Xstop : ℝ} {n : ℕ} {aRate P : ℝ → ℝ},
    0 ≤ Cy → 0 ≤ Cevt → 0 ≤ Cc → 0 ≤ Cv → 0 ≤ te → 0 ≤ S → 0 ≤ e → 0 ≤ Xstop →
    ∀ (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
      (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
    let X := actualImpulse q L te n μ Φ
    AbsolutelyContinuousOnInterval X 0 S → IntegrableOn (deriv X) (Icc 0 S) →
    (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt X (deriv X s) s) →
    (∀ s ∈ Ioo (0:ℝ) S,CurrentWeightedDifferenceIntegral.weight aRate s*‖deriv X s‖ ≤
      numericalPrice q L te S κ Λ Cy Cevt Cc Cv n μ Φ G aRate P s) →
    IntegrableOn aRate (Icc 0 S) →
    (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ aRate s) →
    ∀ XiStar FStar EStar : NNReal,
    (∀ s ∈ Ioo (0:ℝ) S,
      CurrentWeightedDifferenceIntegral.weight aRate s*‖X s‖ ≤ XiStar ∧
      CurrentWeightedDifferenceIntegral.weight aRate s*‖actualDifference q L te n μ Φ s‖ ≤ FStar ∧
      CurrentWeightedDifferenceIntegral.weight aRate s*
        coordinateMaximum q L κ Λ μ n Φ G (time te (tau q L n) s) ≤ EStar ∧ ‖X s‖ ≤ Xstop) →
    (∀ s ∈ Ioo (0:ℝ) S,P s ≤ e*(1+te/tau q L n+s)^m) →
    let H := te/tau q L n+S
    let M := impulseFeedback (tau q L n*h L^beta q) (positionRatio q L n) Cy Cevt Cc H XiStar FStar EStar
    let E := impulseSource (positionRatio q L n) Cevt Cv H (eta q L n) Xstop e
    ∀ s ∈ Icc (0:ℝ) S,CurrentWeightedDifferenceIntegral.weight aRate s*‖X s‖ ≤
      ‖X 0‖+4*M/lam+E*(1+te/tau q L n)^m*W := by
  obtain ⟨W,hW,hGreen⟩ := vector_weighted_polynomial hlam m
  refine ⟨W,hW,?_⟩
  intro q L te S κ Λ Cy Cevt Cc Cv e Xstop n aRate P hy hev hc hv hte hS he hStop μ Φ G
  dsimp only
  intro hX hI hD hPrice ha hRate XiStar FStar EStar hCaps hTail
  let H := te/tau q L n+S
  let A := tau q L n*h L^beta q
  let p := positionRatio q L n
  let M := impulseFeedback A p Cy Cevt Cc H XiStar FStar EStar
  let E := impulseSource p Cevt Cv H (eta q L n) Xstop e
  have hAge : 0 ≤ te/tau q L n := div_nonneg hte (tau_pos q L n).le
  have hH : 0 ≤ H := add_nonneg hAge hS
  have hA : 0 ≤ A := mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)
  have hM : 0 ≤ M := by dsimp only [M,impulseFeedback];positivity
  have hE : 0 ≤ E := by dsimp only [E,impulseSource];positivity
  have hBound (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) :
      CurrentWeightedDifferenceIntegral.weight aRate s*‖deriv (actualImpulse q L te n μ Φ) s‖ ≤
      M+E*(CurrentWeightedDifferenceIntegral.weight aRate s*(1+te/tau q L n+s)^m) := by
    obtain ⟨hx,hf,hd,hxs⟩ := hCaps s hs
    have hp : 1 ≤ (1+te/tau q L n+s)^m := one_le_pow₀ (by linarith only [hAge,hs.1])
    have hh := numerical_caps (A:=A) (p:=p) (H:=H) (η:=eta q L n)
      (show 0 ≤ CurrentWeightedDifferenceIntegral.weight aRate s from (Real.exp_pos _).le)
      hA hy hev hc hv hH he (norm_nonneg _) hp hxs hx hf hd (hTail s hs)
    exact (hPrice s hs).trans hh
  exact hGreen hS hM hE hAge hX hI hD ha hRate hBound

end EulerLean.Patch.ReceiverImpulseWeightedIntegral
