import EulerLean.Patch.ReceiverFineResidualPrice
import EulerLean.Patch.ReceiverImpulseNumericalPrice
import EulerLean.Patch.ActualCoarseParameterDifferenceIntegral
import EulerLean.Patch.WeightedUpperGradientEnvelope

/-! Actual scalar Green comparison for a small-feedback forcing and a
separately integrated physical source. Used for printed56–57 auxiliary rows;
physical row/upper/impulse suppliers remain explicit separate obligations. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverFineWeightedIntegral
open Set Filter MeasureTheory CurrentWeightedDifferenceIntegral
open scoped Topology

private theorem kernel_integral {l s : ℝ} (hl : 0 < l) :
    (∫ v in 0..s,Real.exp (-l*(s-v))) ≤ 1/l := by
  have hI : IntervalIntegrable (fun v : ℝ => Real.exp (-l*(s-v))) volume 0 s :=
    (by fun_prop : Continuous (fun v : ℝ => Real.exp (-l*(s-v)))).intervalIntegrable _ _
  have hD (v : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (-l*(s-z))/l) (Real.exp (-l*(s-v))) v := by
    have hd : HasDerivAt (fun z : ℝ => -l*(s-z)) l v := by
      simpa only [neg_mul,mul_neg,mul_one,neg_neg,id_eq] using ((hasDerivAt_id v).const_sub s).const_mul (-l)
    simpa only [mul_div_cancel_right₀ _ hl.ne'] using hd.exp.div_const l
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hD v) hI]
  simp only [sub_self,mul_zero,Real.exp_zero]
  exact sub_le_self _ (div_nonneg (Real.exp_pos _).le hl.le)

/-- True AC/AE dynamics and two honest source pieces give the mixed Green
bound. P is a genuine integrable nonnegative function, not the conclusion. -/
private theorem mixed_row {a b x F P : ℝ → ℝ} {S lam M E : ℝ}
    (hS : 0 ≤ S) (hlam : 0 < lam) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (ha : IntegrableOn a (Icc (0:ℝ) S)) (hb : IntegrableOn b (Icc (0:ℝ) S))
    (hx : AbsolutelyContinuousOnInterval x 0 S) (hF : IntegrableOn F (Icc (0:ℝ) S))
    (hP : IntegrableOn P (Icc (0:ℝ) S)) (hP0 : ∀ s ∈ Icc (0:ℝ) S,0 ≤ P s)
    (hRate : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ a s)
    (hB : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),b s ≤ lam/4)
    (hD : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt x (b s*x s+F s) s)
    (hBound : ∀ s ∈ Icc (0:ℝ) S, weight a s*|F s| ≤ M+E*P s) :
    ∀ s ∈ Icc (0:ℝ) S,weight a s*|x s| ≤ |x 0|+4*M/lam+E*(∫ v in 0..s,P v) := by
  let c := a-b
  let G := fun s => weight b s*F s
  have hc : IntegrableOn c (Icc (0:ℝ) S) := ha.sub hb
  have hcRate : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),(lam/2)/2 ≤ c s := by
    filter_upwards [hRate,hB] with s has hbs
    dsimp only [c,Pi.sub_apply]
    linarith only [has,hbs]
  obtain ⟨_,hGI,hVOC⟩ := StoppedWeightedReceiverCrossing.weighted_identity hS hx hb hF hD
  have hProduct (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : weight c s*weight b s=weight a s := by
    have sub : Icc (0:ℝ) s ⊆ Icc 0 S := Icc_subset_Icc le_rfl hs.2
    have hai := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (ha.mono_set sub)
    have hbi := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hb.mono_set sub)
    dsimp only [c,weight,Pi.sub_apply]
    rw [←Real.exp_add,intervalIntegral.integral_sub hai hbi]
    congr 1
    ring
  intro s hs
  let K := fun v => Real.exp (-(lam/4)*(s-v))
  have hK : Continuous K := by dsimp only [K];fun_prop
  have hPoint (v : ℝ) (hv : v ∈ Icc (0:ℝ) s) : weight c s*|G v| ≤ M*K v+E*P v := by
    have hvS : v ∈ Icc (0:ℝ) S := ⟨hv.1,hv.2.trans hs.2⟩
    have hRatio := ReceiverTriangularAbsorption.original_weight_ratio hS hc hcRate hvS hs hv.2
    have hRatio' : weight c s/weight c v ≤ K v := by
      simpa only [K,div_div,show (2:ℝ)*2=4 by norm_num] using hRatio
    have hK1 : K v ≤ 1 := Real.exp_le_one_iff.mpr (by
      nlinarith only [hlam,hv.2])
    have hRatio1 := hRatio'.trans hK1
    have hc0 : 0 ≤ weight c s/weight c v := div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hWeighted := mul_le_mul_of_nonneg_left (hBound v hvS) hc0
    have hTerm1 := mul_le_mul_of_nonneg_right hRatio' hM
    have hTerm2 := mul_le_mul_of_nonneg_right hRatio1 (mul_nonneg hE (hP0 v hvS))
    have hEq : weight c s*|G v|=(weight c s/weight c v)*(weight a v*|F v|) := by
      dsimp only [G]
      rw [abs_mul,abs_of_pos (show 0 < weight b v from Real.exp_pos _),←hProduct v hvS]
      field_simp [show weight c v ≠ 0 from (Real.exp_pos _).ne']
    rw [hEq]
    nlinarith only [hWeighted,hTerm1,hTerm2]
  have hSub : Icc (0:ℝ) s ⊆ Icc 0 S := Icc_subset_Icc le_rfl hs.2
  have hG : IntervalIntegrable G volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hGI.mono_set hSub)
  have hPI : IntervalIntegrable P volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hP.mono_set hSub)
  have hCompare := intervalIntegral.integral_mono_on hs.1 (hG.abs.const_mul (weight c s))
    (((hK.intervalIntegrable 0 s).const_mul M).add (hPI.const_mul E)) hPoint
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((hK.intervalIntegrable 0 s).const_mul M) (hPI.const_mul E),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hCompare
  have hInt : weight c s*|∫ v in 0..s,G v| ≤ 4*M/lam+E*(∫ v in 0..s,P v) := by
    have hAbs := mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=G) hs.1)
      (show 0 ≤ weight c s from (Real.exp_pos _).le)
    have hKInt := mul_le_mul_of_nonneg_left (kernel_integral (s:=s) (by positivity : 0 < lam/4)) hM
    have hKInt' : M*(∫ v in 0..s,K v) ≤ 4*M/lam :=
      hKInt.trans_eq (by field_simp)
    exact (hAbs.trans hCompare).trans (add_le_add hKInt' le_rfl)
  have hwRatio := ReceiverTriangularAbsorption.original_weight_ratio hS hc hcRate ⟨le_rfl,hS⟩ hs hs.1
  have hw : weight c s ≤ 1 := by
    simp only [weight,intervalIntegral.integral_same,neg_zero,Real.exp_zero,div_one,sub_zero] at hwRatio
    exact hwRatio.trans (Real.exp_le_one_iff.mpr (by nlinarith only [hlam,hs.1]))
  calc
    _ = weight c s*|weight b s*x s| := by
      rw [abs_mul,abs_of_pos (show 0 < weight b s from Real.exp_pos _),←mul_assoc,hProduct s hs]
    _ = weight c s*|x 0+∫ v in 0..s,G v| := by rw [hVOC s hs]
    _ ≤ weight c s*|x 0|+weight c s*|∫ v in 0..s,G v| := by
      exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (show 0 ≤ weight c s from (Real.exp_pos _).le)).trans_eq (mul_add _ _ _)
    _ ≤ |x 0|+(4*M/lam+E*(∫ v in 0..s,P v)) := add_le_add
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (abs_nonneg (x 0))) hInt
    _ = _ := by ring


/-- Native Euler rates are priced only in the open interval. Altering
only the two measure-zero endpoints derives the same closed Green bound;
no endpoint derivative or endpoint force estimate is asserted. -/
private theorem mixed_row_interior {a b x F P : ℝ → ℝ} {S lam M E : ℝ}
    (hS : 0 ≤ S) (hlam : 0 < lam) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (ha : IntegrableOn a (Icc (0:ℝ) S)) (hb : IntegrableOn b (Icc (0:ℝ) S))
    (hx : AbsolutelyContinuousOnInterval x 0 S) (hF : IntegrableOn F (Icc (0:ℝ) S))
    (hP : IntegrableOn P (Icc (0:ℝ) S)) (hP0 : ∀ s ∈ Icc (0:ℝ) S,0 ≤ P s)
    (hRate : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ a s)
    (hB : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),b s ≤ lam/4)
    (hD : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt x (b s*x s+F s) s)
    (hBound : ∀ s ∈ Ioo (0:ℝ) S, weight a s*|F s| ≤ M+E*P s) :
    ∀ s ∈ Icc (0:ℝ) S,weight a s*|x s| ≤ |x 0|+4*M/lam+E*(∫ v in 0..s,P v) := by
  let Fcut := (Ioo (0:ℝ) S).indicator F
  have hFI : IntegrableOn Fcut (Icc (0:ℝ) S) := hF.indicator measurableSet_Ioo
  have hDC : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),
      HasDerivAt x (b s*x s+Fcut s) s := by
    filter_upwards [hD,ae_restrict_mem measurableSet_Ioo] with s hs hm
    simpa only [Fcut,Set.indicator_of_mem hm] using hs
  have hBC (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : weight a s*|Fcut s| ≤ M+E*P s := by
    by_cases hm : s ∈ Ioo (0:ℝ) S
    · simpa only [Fcut,Set.indicator_of_mem hm] using hBound s hm
    · simpa only [Fcut,Set.indicator_of_notMem hm,abs_zero,mul_zero] using
        add_nonneg hM (mul_nonneg hE (hP0 s hs))
  exact mixed_row hS hlam hM hE ha hb hx hFI hP hP0 hRate hB hDC hBC

/-- A physical polynomial source is paid by the existing genuine weighted
moment, while small feedback keeps the sharp horizon-independent4/lambda
gain. The source constant is fixed before every actual path and interval. -/
private theorem polynomial_row {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ∃ W > 0, ∀ {S M E : ℝ}, 0 ≤ S → 0 ≤ M → 0 ≤ E →
    ∀ (a b x F : ℝ → ℝ),
    IntegrableOn a (Icc (0:ℝ) S) → IntegrableOn b (Icc (0:ℝ) S) →
    AbsolutelyContinuousOnInterval x 0 S → IntegrableOn F (Icc (0:ℝ) S) →
    (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ a s) →
    (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),b s ≤ lam/4) →
    (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt x (b s*x s+F s) s) →
    (∀ s ∈ Ioo (0:ℝ) S,weight a s*|F s| ≤ M+E*(weight a s*(1+s)^n)) →
    ∀ s ∈ Icc (0:ℝ) S,weight a s*|x s| ≤ |x 0|+4*M/lam+E*W := by
  obtain ⟨W,hW,hMoment⟩ := WeightedUpperGradientEnvelope.moment hlam n
  refine ⟨W,hW,?_⟩
  intro S M E hS hM hE a b x F ha hb hx hF hRate hB hD hBound
  have hMom := hMoment hS a ha hRate
  have hP0 (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : 0 ≤ weight a s*(1+s)^n :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith only [hs.1]) _)
  have hRow := mixed_row_interior hS hlam hM hE ha hb hx hF hMom.2.1 hP0 hRate hB hD hBound
  intro s hs
  have hRateSmall : ∀ᵐ v ∂((volume:Measure ℝ).restrict (Ioo 0 s)),lam/2 ≤ a v :=
    hRate.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hs.2) le_rfl))
  have hSmall := hMoment hs.1 a (ha.mono_set (Icc_subset_Icc le_rfl hs.2)) hRateSmall
  exact (hRow s hs).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSmall.2.2 hE))

open Euler Vortex FullChartSmooth Scales SourceNormalizationJetsC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonProjectionsC1
open HierarchyQuietSelectedCommonLowerJetsC1

/-- SAME actual full parameter difference on the original observed clock. -/
def actualDifference (q L te : ℝ) (n : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (s : ℝ) : Parameters :=
  actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (time te (tau q L n) s)-
    actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (time te (tau q L n) s)

private theorem observed_ac {q L te T S : ℝ} {n : ℕ}
    {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    (hClosed : ClosedParameterData q L T n μ Φ)
    (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : time te (tau q L n) S ≤ T) :
    AbsolutelyContinuousOnInterval (actualDifference q L te n μ Φ) 0 S := by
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
  exact hMul

def stableCoefficient (q L te : ℝ) (n : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (s : ℝ) : ℝ :=
  let p := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) (time te (tau q L n) s);
  -SourceStableRateDifference.stableRate (p 1).1 (p 0).1

def actionForce (q L te : ℝ) (n N : ℕ)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (s : ℝ) : ℝ :=
  (ReceiverFineResidualPrice.shapeTerms q L (time te (tau q L n) s) n N Ω μ Φ).1.1

def stableForce (q L te : ℝ) (n N : ℕ)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (s : ℝ) : ℝ :=
  let p := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) (time te (tau q L n) s);
  let D := actualDifference q L te n μ Φ s;
  -(p 0).1.2.2*(SourceSaddleRateDifference.coefficientU (p 1).1 (p 0).1*D.1.2.1+
    SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1*D.1.1)+
    (ReceiverFineResidualPrice.shapeTerms q L (time te (tau q L n) s) n N Ω μ Φ).1.2.2

def phaseForce (q L te : ℝ) (n N : ℕ)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (s : ℝ) : ℝ :=
  let p := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) (time te (tau q L n) s);
  let D := actualDifference q L te n μ Φ s;
  SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*D.1.1+
    SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*D.1.2.1+
    SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*D.1.2.2+
    (ReceiverFineResidualPrice.phaseTerms q L (time te (tau q L n) s) n N Ω μ Φ).1

/-- Intermediate calculus of the already proved native signed packets.
The actual wrapper below will produce these packets from334's inputs. -/
def IntegralData (q L te S : ℝ) (n N : ℕ)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) : Prop :=
    let D := actualDifference q L te n μ Φ
    let A := fun s => (D s).1.1
    let V := fun s => (D s).1.2.2
    let P := fun s => (D s).2.1
    let b := stableCoefficient q L te n μ Φ
    let FA := actionForce q L te n N Ω μ Φ
    let FV := stableForce q L te n N Ω μ Φ
    let FP := phaseForce q L te n N Ω μ Φ
    AbsolutelyContinuousOnInterval A 0 S ∧ AbsolutelyContinuousOnInterval V 0 S ∧
    AbsolutelyContinuousOnInterval P 0 S ∧ IntegrableOn b (Icc 0 S) ∧
    IntegrableOn FA (Icc 0 S) ∧ IntegrableOn FV (Icc 0 S) ∧ IntegrableOn FP (Icc 0 S) ∧
    (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),
      HasDerivAt A (FA s) s ∧ HasDerivAt V (b s*V s+FV s) s ∧ HasDerivAt P (FP s) s) ∧
    ∀ s ∈ Icc (0:ℝ) S, A s=A 0+∫ z in 0..s,FA z ∧ P s=P 0+∫ z in 0..s,FP z ∧
      weight b s*V s=V 0+∫ z in 0..s,weight b z*FV z

private theorem packet_integrals {q L T te S : ℝ} {n N : ℕ}
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (hClosed : ClosedParameterData q L T n μ Φ)
    (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : time te (tau q L n) S ≤ T)
    (hBox : ∀ s ∈ Icc (0:ℝ) S, ∀ h : Fin 2,
      (actualParameters q L (μ h) n (Φ (Fin.last n) h) (time te (tau q L n) s)).1 ∈ smallSaddleBox)
    (hTri : ∀ s ∈ Ioo (0:ℝ) S, SelectedFineTriangularComparisonHelper.FineTriangularData
      q L T (time te (tau q L n) s) te s n N Ω μ Φ)
    (hJet : ∀ s ∈ Ioo (0:ℝ) S, SelectedFinePhaseComparisonHelper.FinePhaseJetData
      q L (time te (tau q L n) s) te s n N Ω μ Φ) :
    IntegralData q L te S n N Ω μ Φ := by
  dsimp only [IntegralData]
  let D := actualDifference q L te n μ Φ
  let A := fun s => (D s).1.1
  let V := fun s => (D s).1.2.2
  let P := fun s => (D s).2.1
  let b := stableCoefficient q L te n μ Φ
  let FA := actionForce q L te n N Ω μ Φ
  let FV := stableForce q L te n N Ω μ Φ
  let FP := phaseForce q L te n N Ω μ Φ
  have hAC := observed_ac hClosed hte hS hEnd
  let Lsh : Parameters →L[ℝ] (ℝ × ℝ × ℝ) := ContinuousLinearMap.fst ℝ _ _
  let LA := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp Lsh
  let LV := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp Lsh)
  let LP : Parameters →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ Plane).comp (ContinuousLinearMap.snd ℝ _ _)
  have hAA : AbsolutelyContinuousOnInterval A 0 S :=
    Flow.absolutelyContinuousOnInterval_continuousLinearMap hAC LA
  have hVA : AbsolutelyContinuousOnInterval V 0 S :=
    Flow.absolutelyContinuousOnInterval_continuousLinearMap hAC LV
  have hPA : AbsolutelyContinuousOnInterval P 0 S :=
    Flow.absolutelyContinuousOnInterval_continuousLinearMap hAC LP
  have hMap : MapsTo (time te (tau q L n)) (Icc (0:ℝ) S) (Icc 0 T) := by
    intro s hs
    exact ⟨add_nonneg hte (mul_nonneg (tau_pos q L n).le hs.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 (tau_pos q L n).le)).trans hEnd⟩
  have htC : Continuous (time te (tau q L n)) := by unfold time; fun_prop
  have hPC (h : Fin 2) : ContinuousOn
      (fun s => actualParameters q L (μ h) n (Φ (Fin.last n) h) (time te (tau q L n) s)) (Icc 0 S) := by
    simpa only [Fin.val_last,Function.comp_def] using ((hClosed (Fin.last n)).1 h).2.comp htC.continuousOn hMap
  have hBC : ContinuousOn b (Icc 0 S) := by
    exact (SourceStableRateDifference.continuousOn_stableRate.comp
      ((hPC 1).fst.prodMk (hPC 0).fst) (fun s hs => ⟨hBox s hs 1,hBox s hs 0⟩)).neg
  have hBI : IntegrableOn b (Icc 0 S) := hBC.integrableOn_compact isCompact_Icc
  have hJ : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),
      HasDerivAt A (FA s) s ∧ HasDerivAt V (b s*V s+FV s) s ∧ HasDerivAt P (FP s) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hA := (hTri s hs).2.1
    have hV := (hTri s hs).2.2.2
    have hP := (hJet s hs).2.2.1
    change HasDerivAt A (FA s) s at hA
    change HasDerivAt P (FP s) s at hP
    refine ⟨hA,?_,hP⟩
    let p := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) (time te (tau q L n) s)
    change HasDerivAt V (b s*V s-(p 0).1.2.2*
      (SourceSaddleRateDifference.coefficientU (p 1).1 (p 0).1*(D s).1.2.1+
        SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1*(D s).1.1)+
      (ReceiverFineResidualPrice.shapeTerms q L (time te (tau q L n) s) n N Ω μ Φ).1.2.2) s at hV
    have he : b s*V s-(p 0).1.2.2*
        (SourceSaddleRateDifference.coefficientU (p 1).1 (p 0).1*(D s).1.2.1+
          SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1*(D s).1.1)+
        (ReceiverFineResidualPrice.shapeTerms q L (time te (tau q L n) s) n N Ω μ Φ).1.2.2=
        b s*V s+FV s := by
      dsimp only [FV,stableForce,p,D]
      ring
    rw [he] at hV
    exact hV
  have hAI := FinitePlaneACIntegralEquation.scalar_integrable hS hAA (hJ.mono fun _ h=>h.1)
  have hVI := FinitePlaneACIntegralEquation.scalar_integrable hS hVA (hJ.mono fun _ h=>h.2.1)
  have hPI := FinitePlaneACIntegralEquation.scalar_integrable hS hPA (hJ.mono fun _ h=>h.2.2)
  have hFV : IntegrableOn FV (Icc 0 S) := by
    have hh := hVI.sub ((hBC.mul (by simpa only [uIcc_of_le hS] using hVA.continuousOn)).integrableOn_compact isCompact_Icc)
    have he : (fun s => b s*V s+FV s)-b*V=FV := by
      funext s
      simp only [Pi.sub_apply,Pi.mul_apply,add_sub_cancel_left]
    rw [he] at hh
    exact hh
  have hZero : IntegrableOn (fun _:ℝ=>(0:ℝ)) (Icc 0 S) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp intervalIntegrable_const
  have hAD : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt A (0*A s+FA s) s := by
    simpa only [zero_mul,zero_add] using hJ.mono (fun _ h=>h.1)
  have hPD : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt P (0*P s+FP s) s := by
    simpa only [zero_mul,zero_add] using hJ.mono (fun _ h=>h.2.2)
  have hEqA := (StoppedWeightedReceiverCrossing.weighted_identity hS hAA hZero hAI hAD).2.2
  have hEqP := (StoppedWeightedReceiverCrossing.weighted_identity hS hPA hZero hPI hPD).2.2
  have hEqV := (StoppedWeightedReceiverCrossing.weighted_identity hS hVA hBI hFV (hJ.mono fun _ h=>h.2.1)).2.2
  refine ⟨hAA,hVA,hPA,hBI,hAI,hFV,hPI,hJ,?_⟩
  intro s hs
  refine ⟨?_,?_,hEqV s hs⟩
  · simpa only [weight,intervalIntegral.integral_zero,neg_zero,Real.exp_zero,one_mul] using hEqA s hs
  · simpa only [weight,intervalIntegral.integral_zero,neg_zero,Real.exp_zero,one_mul] using hEqP s hs

open WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedCoarseComparisonC1 SelectedFineTriangularWeightedRemainderHelper

/-- The literal334 prices, with the stable cross term and phase's
order-one shape columns retained. This is OUTPUT data only. -/
def ForcePrices (Cf CqShape Cshape CqPhase CphaseLower Cevt Cy q L κ Λ te H X Cv : ℝ)
    (n N : ℕ) (Ω : Fin 2 → ℝ → Plane → ℝ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ) (aRate : ℝ → ℝ) (s : ℝ) : Prop :=
  let t := time te (tau q L n) s
  let p := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let D := actualDifference q L te n μ Φ s
  let w := weight aRate s
  let xi := ‖(positionRatio q L n)⁻¹ • ((p 1).2.2-(p 0).2.2)‖
  let PS := ReceiverFineResidualPrice.price w CqShape Cshape (8448*(Cf*‖CenteredChart.axesCLM‖)) Cv
    (positionRatio q L n) (tau q L n*h L^beta q) (eta q L n) Cevt Cy H X xi ‖D‖
    (coordinateMaximum q L κ Λ μ n Φ G t) ‖(ReceiverFineResidualPrice.shapeTerms q L t n N Ω μ Φ).2‖
  let PP := ReceiverFineResidualPrice.price w CqPhase CphaseLower (33792*‖CenteredChart.axesCLM‖) Cv
    (positionRatio q L n) (tau q L n*h L^beta q) (eta q L n) Cevt Cy H X xi ‖D‖
    (coordinateMaximum q L κ Λ μ n Φ G t) |(ReceiverFineResidualPrice.phaseTerms q L t n N Ω μ Φ).2|
  w*|actionForce q L te n N Ω μ Φ s| ≤ PS ∧
  w*|stableForce q L te n N Ω μ Φ s| ≤ |(p 0).1.2.2| *
    (|SourceSaddleRateDifference.coefficientU (p 1).1 (p 0).1| *(w*|D.1.2.1|)+
      |SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1| *(w*|D.1.1|))+PS ∧
  w*|phaseForce q L te n N Ω μ Φ s| ≤
    |SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1| *(w*|D.1.1|)+
    |SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1| *(w*|D.1.2.1|)+
    |SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1| *(w*|D.1.2.2|)+PP

/-- Actual geometry and signed query producers derive AC/L1 and exact
closed-prefix action/stable/phase integrals before the quantitative Green
step. No desired differential or force-price certificate is incoming. -/
theorem actual_integrals
    {Cf Ccentral CqShape Cshape CqPhase CphaseLower Ccompare Cscaled Cevt Cy
      q L T κ Λ τStar r te H X Cv S lam : ℝ} {n N : ℕ} {aRate : ℝ → ℝ}
    (hCf : 0 < Cf) (hJac : ShapeJacobianBounds Cf)
    (hCqS : 0 ≤ CqShape) (hCqP : 0 ≤ CqPhase) (hL : 0 ≤ L)
    (hEvt : 0 ≤ Cevt) (hCv : 0 ≤ Cv)
    (hStatic : CoarseInternalQuadraticCapability Ccentral CqShape CqPhase) (hn : n ≤ N)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (hClosed : ClosedParameterData q L T n μ Φ)
    (hJets : ActualParameterJetsData q L T n N Ω μ Φ)
    (hScaled : ScaledQueryData q L 0 (T/tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)))
    (hLower : ActualLowerShapeData q L T κ Λ τStar Cy Cshape μ n Φ G)
    (hActual : ActualCoordinateData q L T κ Λ τStar Cy CphaseLower Ccompare μ n Φ G)
    (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : time te (tau q L n) S ≤ T)
    (hPatch : ∀ s ∈ Ioo (0:ℝ) S, ActualFinePatchSizeData q L r (time te (tau q L n) s) n Ω μ)
    (hClock : ∀ s ∈ Ioo (0:ℝ) S, ∀ j : Fin n,time te (tau q L n) s/tau q L j ≤ τStar)
    (hParam : ∀ s ∈ Icc (0:ℝ) S, ∀ h : Fin 2,
      let t := time te (tau q L n) s
      (actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1 ∈ smallSaddleBox ∧
      ‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖ ≤ 1/16 ∧
      CenteredChart.axesCLM (fun i => CorrectedEnergyStatic.center
        (Euler.CanonicalSpatialRescaling.density (d q L n) 1 (μ h n i t)))=
        inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t))
    (hlam : 0 < lam) (ha : IntegrableOn aRate (Icc (0:ℝ) S))
    (hRate : ∀ᵐ z ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ aRate z)
    (hAge : ∀ s ∈ Ioo (0:ℝ) S,time te (tau q L n) s/tau q L n ≤ H)
    (hVar : ∀ s ∈ Ioo (0:ℝ) S, ∀ h : Fin 2,
      (∑ i : Fin 4, CorrectedEnergyStatic.variance (μ h n i (time te (tau q L n) s))) ≤ 8*Cv*(a q L n)^2)
    (hXi : ∀ s ∈ Ioo (0:ℝ) S,
      ‖(positionRatio q L n)⁻¹ •
      ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (time te (tau q L n) s)).2.2-
       (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (time te (tau q L n) s)).2.2)‖ ≤ X) :
    IntegralData q L te S n N Ω μ Φ ∧
    ∀ s ∈ Ioo (0:ℝ) S, ForcePrices Cf CqShape Cshape CqPhase CphaseLower Cevt Cy
      q L κ Λ te H X Cv n N Ω μ Φ G aRate s := by
  have hAt (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) := by
    have ht : time te (tau q L n) s ∈ Ioo (0:ℝ) T := by
      refine ⟨add_pos_of_nonneg_of_pos hte (mul_pos (tau_pos q L n) hs.1),?_⟩
      have hh := mul_lt_mul_of_pos_left hs.2 (tau_pos q L n)
      change te+tau q L n*s<T
      change te+tau q L n*S≤T at hEnd
      linarith only [hh,hEnd]
    exact ReceiverFineResidualPrice.at_query hCf hJac hCqS hCqP hL hEvt hCv hStatic hn
      Ω μ Φ G hJets hScaled hLower hActual (hPatch s hs) ht rfl (hClock s hs)
      (hParam s (Ioo_subset_Icc_self hs)) hS hlam (Ioo_subset_Icc_self hs) ha hRate
      (hAge s hs) (hVar s hs) (hXi s hs)
  have hPackets (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) :
      SelectedFineTriangularComparisonHelper.FineTriangularData q L T (time te (tau q L n) s) te s n N Ω μ Φ ∧
      SelectedFinePhaseComparisonHelper.FinePhaseJetData q L (time te (tau q L n) s) te s n N Ω μ Φ ∧
      ForcePrices Cf CqShape Cshape CqPhase CphaseLower Cevt Cy q L κ Λ te H X Cv n N Ω μ Φ G aRate s := by
    obtain ⟨_,_,_,_,_,_,hTri,hJet,_,_,hPA,hPV,hPP⟩ := hAt s hs
    refine ⟨hTri,hJet,?_⟩
    exact ⟨hPA,hPV,hPP⟩
  exact ⟨packet_integrals Ω μ Φ hClosed hte hS hEnd
    (fun s hs h => (hParam s hs h).1) (fun s hs => (hPackets s hs).1)
    (fun s hs => (hPackets s hs).2.1),fun s hs => (hPackets s hs).2.2⟩

/-- The literal334 price after taking only the displayed weighted caps.
No smallness of the phase-to-shape feedback is inserted here. -/
def feedbackPrice (Cq Cl Cp Cv alpha A eta evt Cy H X Xi F E : ℝ) : ℝ :=
  (2*Cq*alpha^2*(evt*alpha^2*H+X))*Xi+
    (2*Cq*evt*A*H+32*Cl*A)*F+(135168*Cl*A*(5+4*Cy))*E+16*Cp*Cv*eta^2

private theorem price_from_caps {w Cq Cl Cp Cv alpha A eta evt Cy H X xi Ef El upper Xi F E : ℝ}
    (hCq : 0 ≤ Cq) (hCl : 0 ≤ Cl) (hA : 0 ≤ A) (hEvt : 0 ≤ evt)
    (hCy : 0 ≤ Cy) (hH : 0 ≤ H) (hX : 0 ≤ X)
    (hXi : w*xi ≤ Xi) (hEf : w*Ef ≤ F) (hEl : w*El ≤ E) :
    ReceiverFineResidualPrice.price w Cq Cl Cp Cv alpha A eta evt Cy H X xi Ef El upper ≤
      feedbackPrice Cq Cl Cp Cv alpha A eta evt Cy H X Xi F E+w*upper := by
  have h1 := mul_le_mul_of_nonneg_left hXi
    (by positivity : 0 ≤ 2*Cq*alpha^2*(evt*alpha^2*H+X))
  have h2 := mul_le_mul_of_nonneg_left hEf (by positivity : 0 ≤ 2*Cq*evt*A*H+32*Cl*A)
  have h3 := mul_le_mul_of_nonneg_left hEl (by positivity : 0 ≤ 135168*Cl*A*(5+4*Cy))
  dsimp only [ReceiverFineResidualPrice.price,feedbackPrice]
  linarith only [h1,h2,h3]

private theorem three_columns {a b c x y z X Y Z C : ℝ}
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hcoef : |a|+|b|+|c| ≤ C) (hX : x ≤ X) (hY : y ≤ Y) (hZ : z ≤ Z) :
    |a| *x+|b| *y+|c| *z ≤ C*(X+Y+Z) := by
  have ha : |a| ≤ C := by linarith only [hcoef,abs_nonneg b,abs_nonneg c]
  have hb : |b| ≤ C := by linarith only [hcoef,abs_nonneg a,abs_nonneg c]
  have hc : |c| ≤ C := by linarith only [hcoef,abs_nonneg a,abs_nonneg b]
  have h1 := mul_le_mul ha hX hx hC
  have h2 := mul_le_mul hb hY hy hC
  have h3 := mul_le_mul hc hZ hz hC
  nlinarith only [h1,h2,h3]

private theorem age_source_bound {w e s₀ s upper : ℝ} (m : ℕ)
    (hw : 0 ≤ w) (he : 0 ≤ e) (hs₀ : 0 ≤ s₀) (hs : 0 ≤ s)
    (hUpper : upper ≤ e*(1+s₀+s)^m) :
    w*upper ≤ (e*(1+s₀)^m)*(w*(1+s)^m) := by
  have hBase : 1+s₀+s ≤ (1+s₀)*(1+s) := by nlinarith only [mul_nonneg hs₀ hs]
  have hPow := pow_le_pow_left₀ (by linarith only [hs₀,hs] : 0 ≤ 1+s₀+s) hBase m
  rw [mul_pow] at hPow
  exact ((mul_le_mul_of_nonneg_left hUpper hw).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow he) hw)).trans_eq (by ring)

/-- The three actual weighted Green rows, before coupled absorption.
C and the polynomial moment precede ALL hierarchy scales, paths and caps.
The physical upper columns and original-age shift remain literal inputs
with separate proved suppliers; no final auxiliary bound is assumed. -/
theorem weighted_from_caps {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    ∃ C : ℝ,1 ≤ C ∧ ∃ W > 0,
    ∀ {Cf CqShape Cshape CqPhase CphaseLower Cevt Cy q L κ Λ te H X Cv S eS eP : ℝ}
      {n N : ℕ} {aRate : ℝ → ℝ},
    0 ≤ Cf → 0 ≤ CqShape → 0 ≤ Cshape → 0 ≤ CqPhase → 0 ≤ CphaseLower →
    0 ≤ Cevt → 0 ≤ Cy → 0 ≤ Cv → 0 ≤ H → 0 ≤ X → 0 ≤ S → 0 ≤ te → 0 ≤ eS → 0 ≤ eP →
    ∀ (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
      (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
    IntegralData q L te S n N Ω μ Φ →
    (∀ s ∈ Ioo (0:ℝ) S,ForcePrices Cf CqShape Cshape CqPhase CphaseLower Cevt Cy
      q L κ Λ te H X Cv n N Ω μ Φ G aRate s) →
    IntegrableOn aRate (Icc (0:ℝ) S) →
    (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ aRate s) →
    ∀ XiStar FStar EStar AStar UStar VStar vQuiet : NNReal,
    (∀ s ∈ Ioo (0:ℝ) S,
      let t := time te (tau q L n) s
      let p := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) t
      let D := actualDifference q L te n μ Φ s
      let w := weight aRate s
      w*‖(positionRatio q L n)⁻¹ • ((p 1).2.2-(p 0).2.2)‖ ≤ XiStar ∧
      w*‖D‖ ≤ FStar ∧ w*coordinateMaximum q L κ Λ μ n Φ G t ≤ EStar ∧
      w*|D.1.1| ≤ AStar ∧ w*|D.1.2.1| ≤ UStar ∧ w*|D.1.2.2| ≤ VStar ∧ |(p 0).1.2.2| ≤ vQuiet) →
    (∀ s ∈ Icc (0:ℝ) S,∀ h : Fin 2,
      (actualParameters q L (μ h) n (Φ (Fin.last n) h) (time te (tau q L n) s)).1 ∈ smallSaddleBox) →
    (∀ s ∈ Ioo (0:ℝ) S,C*|(actualParameters q L (μ 0) n (Φ (Fin.last n) 0)
      (time te (tau q L n) s)).1.2.2| ≤ 1/16) →
    (∀ s ∈ Ioo (0:ℝ) S,
      ‖(ReceiverFineResidualPrice.shapeTerms q L (time te (tau q L n) s) n N Ω μ Φ).2‖ ≤ eS*(1+(te/tau q L n)+s)^m ∧
      |(ReceiverFineResidualPrice.phaseTerms q L (time te (tau q L n) s) n N Ω μ Φ).2| ≤ eP*(1+(te/tau q L n)+s)^m) →
    let MS := feedbackPrice CqShape Cshape (8448*(Cf*‖CenteredChart.axesCLM‖)) Cv
      (positionRatio q L n) (tau q L n*h L^beta q) (eta q L n) Cevt Cy H X XiStar FStar EStar
    let MP := feedbackPrice CqPhase CphaseLower (33792*‖CenteredChart.axesCLM‖) Cv
      (positionRatio q L n) (tau q L n*h L^beta q) (eta q L n) Cevt Cy H X XiStar FStar EStar
    let D := actualDifference q L te n μ Φ
    ∀ s ∈ Icc (0:ℝ) S,
      weight aRate s*|(D s).1.1| ≤ |(D 0).1.1|+4*MS/lam+eS*(1+(te/tau q L n))^m*W ∧
      weight aRate s*|(D s).1.2.2| ≤ |(D 0).1.2.2|+
        4*((vQuiet:ℝ)*C*((UStar:ℝ)+AStar)+MS)/lam+eS*(1+(te/tau q L n))^m*W ∧
      weight aRate s*|(D s).2.1| ≤ |(D 0).2.1|+
        4*(C*((AStar:ℝ)+UStar+VStar)+MP)/lam+eP*(1+(te/tau q L n))^m*W := by
  obtain ⟨CS,hCS,hSaddle⟩ := SourceStableRateDifference.exists_bound
  obtain ⟨CP,hCP,hPhase⟩ := SourcePhaseRateDifference.exists_bound
  obtain ⟨W,hW,hGreen⟩ := polynomial_row hlam m
  let C := max CS CP
  have hC : 1 ≤ C := hCS.trans (le_max_left _ _)
  refine ⟨C,hC,W,hW,?_⟩
  intro Cf CqShape Cshape CqPhase CphaseLower Cevt Cy q L κ Λ te H X Cv S eS eP n N aRate
    hCf hCqS hCsh hCqP hCph hEvt hCy hCv hH hX hS hte heS heP Ω μ Φ G hInt hPrices ha hRate
    XiStar FStar EStar AStar UStar VStar vQuiet hCaps hBox hQuiet hUpper
  dsimp only
  let s₀ := te/tau q L n
  have hs₀ : 0 ≤ s₀ := div_nonneg hte (tau_pos q L n).le
  let D := actualDifference q L te n μ Φ
  let A := fun s => (D s).1.1
  let V := fun s => (D s).1.2.2
  let P := fun s => (D s).2.1
  let b := stableCoefficient q L te n μ Φ
  let FA := actionForce q L te n N Ω μ Φ
  let FV := stableForce q L te n N Ω μ Φ
  let FP := phaseForce q L te n N Ω μ Φ
  let MS := feedbackPrice CqShape Cshape (8448*(Cf*‖CenteredChart.axesCLM‖)) Cv
    (positionRatio q L n) (tau q L n*h L^beta q) (eta q L n) Cevt Cy H X XiStar FStar EStar
  let MP := feedbackPrice CqPhase CphaseLower (33792*‖CenteredChart.axesCLM‖) Cv
    (positionRatio q L n) (tau q L n*h L^beta q) (eta q L n) Cevt Cy H X XiStar FStar EStar
  have hA0 : 0 ≤ tau q L n*h L^beta q :=
    mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)
  have hMS : 0 ≤ MS := by dsimp only [MS,feedbackPrice]; positivity
  have hMP : 0 ≤ MP := by dsimp only [MP,feedbackPrice]; positivity
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  obtain ⟨hAA,hVA,hPA,hBI,hAI,hVI,hPI,hD,_⟩ := hInt
  have hBounds (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) :
      weight aRate s*|FA s| ≤ MS+(eS*(1+s₀)^m)*(weight aRate s*(1+s)^m) ∧
      weight aRate s*|FV s| ≤ (vQuiet:ℝ)*C*((UStar:ℝ)+AStar)+MS+
        (eS*(1+s₀)^m)*(weight aRate s*(1+s)^m) ∧
      weight aRate s*|FP s| ≤ C*((AStar:ℝ)+UStar+VStar)+MP+
        (eP*(1+s₀)^m)*(weight aRate s*(1+s)^m) := by
    let p := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) (time te (tau q L n) s)
    let w := weight aRate s
    have hw : 0 ≤ w := (Real.exp_pos _).le
    obtain ⟨hXi,hF,hE,hA,hU,hV,hQ⟩ := hCaps s hs
    have hPS := price_from_caps hCqS hCsh hA0 hEvt hCy hH hX hXi hF hE
      (Cp:=8448*(Cf*‖CenteredChart.axesCLM‖)) (Cv:=Cv) (eta:=eta q L n) (alpha:=positionRatio q L n)
      (upper:=‖(ReceiverFineResidualPrice.shapeTerms q L (time te (tau q L n) s) n N Ω μ Φ).2‖)
    have hPP := price_from_caps hCqP hCph hA0 hEvt hCy hH hX hXi hF hE
      (Cp:=33792*‖CenteredChart.axesCLM‖) (Cv:=Cv) (eta:=eta q L n) (alpha:=positionRatio q L n)
      (upper:=|(ReceiverFineResidualPrice.phaseTerms q L (time te (tau q L n) s) n N Ω μ Φ).2|)
    have hUS := age_source_bound m hw heS hs₀ hs.1.le (hUpper s hs).1
    have hUP := age_source_bound m hw heP hs₀ hs.1.le (hUpper s hs).2
    obtain ⟨hFA,hFV,hFP⟩ := hPrices s hs
    have hSB := (hSaddle (p 1).1 (hBox s (Ioo_subset_Icc_self hs) 1)
      (p 0).1 (hBox s (Ioo_subset_Icc_self hs) 0)).1.2.1
    have hPB := (hPhase (p 1).1 (hBox s (Ioo_subset_Icc_self hs) 1)
      (p 0).1 (hBox s (Ioo_subset_Icc_self hs) 0)).2
    have hSC : |SourceSaddleRateDifference.coefficientU (p 1).1 (p 0).1|+
        |SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1|+
        |SourceSaddleRateDifference.coefficientV (p 1).1 (p 0).1| ≤ C := by
      linarith only [hSB,show CS ≤ C from le_max_left _ _]
    have hPC : |SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1|+
        |SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1|+
        |SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1| ≤ C := hPB.trans (le_max_right _ _)
    have hStable := three_columns hC0 (mul_nonneg hw (abs_nonneg _))
      (mul_nonneg hw (abs_nonneg _)) (le_refl (0:ℝ)) hSC hU hA (le_refl (0:ℝ))
    simp only [mul_zero,add_zero] at hStable
    have hCross := mul_le_mul hQ hStable
      (add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg hw (abs_nonneg _)))
        (mul_nonneg (abs_nonneg _) (mul_nonneg hw (abs_nonneg _)))) vQuiet.coe_nonneg
    have hPhaseCols := three_columns hC0 (mul_nonneg hw (abs_nonneg _))
      (mul_nonneg hw (abs_nonneg _)) (mul_nonneg hw (abs_nonneg _)) hPC hA hU hV
    dsimp only [ForcePrices] at hFA hFV hFP
    change weight aRate s*|FA s| ≤ _ at hFA
    change weight aRate s*|FV s| ≤ _ at hFV
    change weight aRate s*|FP s| ≤ _ at hFP
    dsimp only [MS,MP,w,p] at *
    refine ⟨?_,?_,?_⟩ <;> nlinarith only [hFA,hFV,hFP,hPS,hPP,hUS,hUP,hCross,hPhaseCols]
  have hB : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)), b s ≤ lam/4 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    let p := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) (time te (tau q L n) s)
    have hGuard : CS*|(p 0).1.2.2| ≤ 1/16 :=
      (mul_le_mul_of_nonneg_right (le_max_left CS CP) (abs_nonneg _)).trans (hQuiet s hs)
    have hh := (hSaddle (p 1).1 (hBox s (Ioo_subset_Icc_self hs) 1)
      (p 0).1 (hBox s (Ioo_subset_Icc_self hs) 0)).2.2 hGuard
    have hPhysical : 0 < Vortex.lambda := by unfold Vortex.lambda; positivity
    change -SourceStableRateDifference.stableRate (p 1).1 (p 0).1 ≤ lam/4
    linarith only [hh,hPhysical,hlam]
  have hZeroI : IntegrableOn (fun _:ℝ=>(0:ℝ)) (Icc 0 S) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp intervalIntegrable_const
  have hZeroB : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)), (0:ℝ) ≤ lam/4 :=
    Eventually.of_forall fun _ => by linarith only [hlam]
  have hDA : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt A (0*A s+FA s) s := by
    simpa only [zero_mul,zero_add] using hD.mono (fun _ h=>h.1)
  have hDP : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt P (0*P s+FP s) s := by
    simpa only [zero_mul,zero_add] using hD.mono (fun _ h=>h.2.2)
  have hAS := hGreen hS hMS (by positivity : 0 ≤ eS*(1+s₀)^m) aRate (fun _=>0) A FA
    ha hZeroI hAA hAI hRate hZeroB hDA (fun s hs => (hBounds s hs).1)
  have hVS := hGreen hS (add_nonneg (by positivity) hMS) (by positivity : 0 ≤ eS*(1+s₀)^m)
    aRate b V FV ha hBI hVA hVI hRate hB (hD.mono fun _ h=>h.2.1) (fun s hs => (hBounds s hs).2.1)
  have hPS := hGreen hS (add_nonneg (by positivity) hMP) (by positivity : 0 ≤ eP*(1+s₀)^m)
    aRate (fun _=>0) P FP ha hZeroI hPA hPI hRate hZeroB hDP (fun s hs => (hBounds s hs).2.2)
  exact fun s hs => ⟨hAS s hs,hVS s hs,hPS s hs⟩

end EulerLean.Patch.ReceiverFineWeightedIntegral
