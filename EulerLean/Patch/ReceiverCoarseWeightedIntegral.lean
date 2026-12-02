import EulerLean.Patch.ActualCoarseUnweightedPrefix
import EulerLean.Patch.ActualCoarseLateMaximum
import EulerLean.Patch.ReceiverImpulseWeightedIntegral

/-! Actual cubic/squared coarse row integrated against the true receiver
weight. The literal maximum need not be assigned an AC certificate. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverCoarseWeightedIntegral
open Set Filter MeasureTheory CurrentWeightedDifferenceIntegral
open scoped Topology

/-- A genuine nonnegative price and its proved integral inequality suffice;
no absolute continuity or derivative of the maximum is assumed. -/
private theorem weighted_constant {E P aRate : ℝ → ℝ} {S lam M : ℝ}
    (hS : 0 ≤ S) (hlam : 0 < lam) (hM : 0 ≤ M)
    (hP : IntegrableOn P (Icc (0:ℝ) S))
    (hP0 : ∀ s ∈ Ioo (0:ℝ) S,0 ≤ P s)
    (hInitial : 0 ≤ E 0)
    (hIntegral : ∀ s ∈ Icc (0:ℝ) S,E s ≤ E 0+∫ v in 0..s,P v)
    (ha : IntegrableOn aRate (Icc (0:ℝ) S))
    (hRate : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ aRate s)
    (hBound : ∀ s ∈ Ioo (0:ℝ) S,weight aRate s*P s ≤ M) :
    ∀ s ∈ Icc (0:ℝ) S,weight aRate s*E s ≤ E 0+4*M/lam := by
  let Y := (Ioo (0:ℝ) S).indicator P
  have hY : IntegrableOn Y (Icc (0:ℝ) S) := hP.indicator measurableSet_Ioo
  have hBY (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : weight aRate s*|Y s| ≤ M := by
    by_cases hm : s ∈ Ioo (0:ℝ) S
    · simpa only [Y,Set.indicator_of_mem hm,abs_of_nonneg (hP0 s hm)] using hBound s hm
    · simpa only [Y,Set.indicator_of_notMem hm,abs_zero,mul_zero] using hM
  have hEq : P =ᵐ[(volume:Measure ℝ).restrict (Icc 0 S)] Y := by
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (Set.indicator_of_mem hs P).symm
  have hConv := ReceiverTriangularAbsorption.weighted_convolution hS hlam
    (show (0:ℝ) ≤ lam/4 by positivity) hM ha hY hRate hBY
  have hw0 : weight aRate 0=1 := by
    simp only [weight,intervalIntegral.integral_same,neg_zero,Real.exp_zero]
  intro s hs
  have hSub : Icc (0:ℝ) s ⊆ Icc 0 S := Icc_subset_Icc le_rfl hs.2
  have hIntEq : (∫ v in 0..s,P v) = ∫ v in 0..s,Y v := by
    apply intervalIntegral.integral_congr_ae_restrict
    exact hEq.filter_mono (ae_mono (Measure.restrict_mono
      (show uIoc (0:ℝ) s ⊆ Icc 0 S from by
        rw [uIoc_of_le hs.1]
        exact Ioc_subset_Icc_self.trans hSub) le_rfl))
  have hGain := (hConv s hs).2
  simp only [zero_mul,Real.exp_zero,one_mul] at hGain
  have hRatio := ReceiverTriangularAbsorption.original_weight_ratio hS ha hRate ⟨le_rfl,hS⟩ hs hs.1
  rw [hw0,div_one,sub_zero] at hRatio
  have hw1 : weight aRate s ≤ 1 := hRatio.trans (Real.exp_le_one_iff.mpr (by nlinarith only [hlam,hs.1]))
  have hI := mul_le_mul_of_nonneg_left (hIntegral s hs) (show 0 ≤ weight aRate s from (Real.exp_pos _).le)
  rw [mul_add,hIntEq] at hI
  exact hI.trans (add_le_add
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw1 hInitial)
    ((mul_le_mul_of_nonneg_left (le_abs_self (∫ v in 0..s,Y v)) (Real.exp_pos _).le).trans hGain))


/-- Literal local reuse of the already proved375 polynomial-cap proof. -/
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

/-- Integrate a continuous actual maximum subsolution, retaining the
inherited value and a separate full-age polynomial source. -/
private theorem weighted_polynomial {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    ∃ W > 0,∀ {E P aRate : ℝ → ℝ} {S M F s₀ : ℝ},
    0 ≤ S → 0 ≤ M → 0 ≤ F → 0 ≤ s₀ →
    IntegrableOn P (Icc (0:ℝ) S) →
    (∀ s ∈ Ioo (0:ℝ) S,0 ≤ P s) → 0 ≤ E 0 →
    (∀ s ∈ Icc (0:ℝ) S,E s ≤ E 0+∫ v in 0..s,P v) →
    IntegrableOn aRate (Icc (0:ℝ) S) →
    (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ aRate s) →
    (∀ s ∈ Ioo (0:ℝ) S,weight aRate s*P s ≤ M+F*(weight aRate s*(1+s₀+s)^m)) →
    ∀ s ∈ Icc (0:ℝ) S,weight aRate s*E s ≤ E 0+4*M/lam+F*(1+s₀)^m*W := by
  obtain ⟨B,hB,hPoly⟩ := polynomial_weight_bound hlam m
  refine ⟨4*B/lam,by positivity,?_⟩
  intro E P aRate S M F s₀ hS hM hF hs₀ hP hP0 hInitial hIntegral ha hRate hBound
  have hConst (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) :
      weight aRate s*P s ≤ M+F*(1+s₀)^m*B := by
    have hPow := pow_le_pow_left₀ (by linarith only [hs₀,hs.1] : 0 ≤ 1+s₀+s)
      (by nlinarith only [mul_nonneg hs₀ hs.1.le] : 1+s₀+s ≤ (1+s₀)*(1+s)) m
    rw [mul_pow] at hPow
    have h1 := mul_le_mul_of_nonneg_left hPow (show 0 ≤ weight aRate s from (Real.exp_pos _).le)
    have h2 := mul_le_mul_of_nonneg_left (hPoly hS aRate ha hRate s (Ioo_subset_Icc_self hs))
      (pow_nonneg (by linarith only [hs₀] : 0 ≤ 1+s₀) m)
    have hP : weight aRate s*(1+s₀+s)^m ≤ (1+s₀)^m*B := by nlinarith only [h1,h2]
    exact (hBound s hs).trans (by nlinarith only [mul_le_mul_of_nonneg_left hP hF])
  have hRow := weighted_constant hS hlam (by positivity : 0 ≤ M+F*(1+s₀)^m*B)
    hP hP0 hInitial hIntegral ha hRate hConst
  intro s hs
  exact (hRow s hs).trans_eq (by ring)

open Euler Vortex Scales SourceNormalizationJetsC1 CorrectedEnergyStatic HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedLowerCoordinateC1 WeightedWienerSpace

def feedbackCoefficient (M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear Cgraph σ : ℝ) : ℝ :=
  ActualCoarseAlignedCenterPreliminaryPayment.feedback M C Cy CpMean+
    ActualCoarseCombinedPayment.rowFeedback M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear+
    ActualCoarseGraphPayment.feedback Cgraph Cy σ

def fineCoefficient (C Cfine Cc Cevt Cs Cp Caction Cpatch Cgraph : ℝ) : ℝ :=
  64*C*Cfine+(1064+256*Cevt)*Cc+
    (4*Cc*(16*(Cs+Cp)+64)+256*(Caction+Cpatch+2)*C*Cfine)+64*Cgraph*Cc

def varianceCoefficient (C Cgap Cv Cs Cp Caction Cpatch Cgraph : ℝ) : ℝ :=
  (22528*C+16*Cgap+7680)*Cv+
    (16*Cv*(1408*(Cs+Cp)+5632)+90112*(Caction+Cpatch+2)*C*Cv)+22528*Cgraph*Cv

def tailCoefficient (C Cs Cp Caction Cpatch Cgraph : ℝ) : ℝ :=
  C+1+(Cs+Cp+4+4*(Caction+Cpatch+2)*C)+Cgraph

/-- Exact decomposition of the actual355 price; the cubic fine term
and quadratic impulse are distinct before any component cap. -/
private theorem price_eq (q L M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
    Cfine Cv Cevt Cgraph σ Cgap : ℝ) (n : ℕ) (E F Xi Tail : ℝ) :
    ActualCoarseLateMaximum.price q L M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
      Cfine Cv Cevt Cgraph σ Cgap n E F Xi Tail =
    feedbackCoefficient M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear Cgraph σ*
      (tau q L n/tau q L (n-1)+tau q L n*h L^beta q)*E+
    fineCoefficient C Cfine Cc Cevt Cs Cp Caction Cpatch Cgraph*(positionRatio q L n)^3*F+
    8*(positionRatio q L n)^2*Xi+
    varianceCoefficient C Cgap Cv Cs Cp Caction Cpatch Cgraph*(eta q L n)^2+
    tailCoefficient C Cs Cp Caction Cpatch Cgraph*Tail := by
  unfold ActualCoarseLateMaximum.price ActualCoarseAlignedCenterSharpPayment.price
    ActualCoarseCombinedPayment.rowPrice ActualCoarseGraphPayment.price
    feedbackCoefficient fineCoefficient varianceCoefficient tailCoefficient
  ring

private theorem linear_caps {w κ α ν V D E F Xi Tail poly e EStar FStar XiStar : ℝ}
    (hw : 0 ≤ w) (hκ : 0 ≤ κ) (hα : 0 ≤ α) (hν : 0 ≤ ν) (hV : 0 ≤ V) (hD : 0 ≤ D)
    (hPoly : 1 ≤ poly) (hE : w*E ≤ EStar) (hF : w*F ≤ FStar) (hXi : w*Xi ≤ XiStar)
    (hTail : Tail ≤ e*poly) :
    w*(κ*E+α*F+ν*Xi+V+D*Tail) ≤
      κ*EStar+α*FStar+ν*XiStar+(V+D*e)*(w*poly) := by
  have h1 := mul_le_mul_of_nonneg_left hE hκ
  have h2 := mul_le_mul_of_nonneg_left hF hα
  have h3 := mul_le_mul_of_nonneg_left hXi hν
  have h4 := mul_le_mul_of_nonneg_left hTail (mul_nonneg hw hD)
  have h5 := mul_le_mul_of_nonneg_left hPoly (mul_nonneg hw hV)
  nlinarith only [h1,h2,h3,h4,h5]

/-- The actual coarse finite maximum at the true event-relative clock. -/
def actualMaximum (q L κ Λ te : ℝ) (n : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ) (s : ℝ) : ℝ :=
  coordinateMaximum q L κ Λ μ n Φ G (time te (tau q L n) s)

def actualPrice (q L κ Λ te M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
    Cfine Cv Cevt Cgraph σ Cgap : ℝ) (n : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (Tail : ℝ → ℝ) (s : ℝ) : ℝ :=
  ActualCoarseLateMaximum.price q L M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
    Cfine Cv Cevt Cgraph σ Cgap n (actualMaximum q L κ Λ te n μ Φ G s)
    ‖ReceiverFineWeightedIntegral.actualDifference q L te n μ Φ s‖
    ‖ReceiverImpulseWeightedIntegral.actualImpulse q L te n μ Φ s‖ (Tail s)

/-- Apply the price to genuine weighted component caps. The integral
supplier is the actual local coarse-row producer; no max AC is required. -/
theorem weighted_from_caps {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    ∃ W > 0,∀ {q L κ Λ te S M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
      Cfine Cv Cevt Cgraph σ Cgap e : ℝ} {n : ℕ} {aRate Tail : ℝ → ℝ},
    0 ≤ M → 0 ≤ C → 0 ≤ Cy → 0 ≤ CpMean → 0 ≤ Csh → 0 ≤ Cph → 0 ≤ Caction → 0 ≤ Cpatch →
    0 ≤ Cs → 0 ≤ Cp → 0 ≤ Cc → 0 ≤ Ccentral → 0 ≤ CqShape → 0 ≤ CqPhase → 0 ≤ Clinear →
    0 ≤ Cfine → 0 ≤ Cv → 0 ≤ Cevt → 0 ≤ Cgraph → 0 < σ → 0 ≤ Cgap → 0 ≤ te → 0 ≤ S → 0 ≤ e →
    ∀ (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
      (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
    let E := actualMaximum q L κ Λ te n μ Φ G
    let P := actualPrice q L κ Λ te M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
      Cfine Cv Cevt Cgraph σ Cgap n μ Φ G Tail
    IntegrableOn P (Icc (0:ℝ) S) →
    (∀ s ∈ Icc (0:ℝ) S,E s ≤ E 0+∫ v in 0..s,P v) →
    IntegrableOn aRate (Icc (0:ℝ) S) →
    (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ aRate s) →
    ∀ EStar FStar XiStar : NNReal,
    (∀ s ∈ Ioo (0:ℝ) S,
      weight aRate s*E s ≤ EStar ∧
      weight aRate s*‖ReceiverFineWeightedIntegral.actualDifference q L te n μ Φ s‖ ≤ FStar ∧
      weight aRate s*‖ReceiverImpulseWeightedIntegral.actualImpulse q L te n μ Φ s‖ ≤ XiStar ∧ 0 ≤ Tail s) →
    (∀ s ∈ Ioo (0:ℝ) S,Tail s ≤ e*(1+te/tau q L n+s)^m) →
    let feedback := feedbackCoefficient M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear Cgraph σ*
      (tau q L n/tau q L (n-1)+tau q L n*h L^beta q)
    let fine := fineCoefficient C Cfine Cc Cevt Cs Cp Caction Cpatch Cgraph*(positionRatio q L n)^3
    let impulse := 8*(positionRatio q L n)^2
    let source := varianceCoefficient C Cgap Cv Cs Cp Caction Cpatch Cgraph*(eta q L n)^2+
      tailCoefficient C Cs Cp Caction Cpatch Cgraph*e
    ∀ s ∈ Icc (0:ℝ) S,weight aRate s*E s ≤
      E 0+4*(feedback*EStar+fine*FStar+impulse*XiStar)/lam+source*(1+te/tau q L n)^m*W := by
  obtain ⟨W,hW,hGreen⟩ := weighted_polynomial hlam m
  refine ⟨W,hW,?_⟩
  intro q L κ Λ te S M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
    Cfine Cv Cevt Cgraph σ Cgap e n aRate Tail hM hC hy hMean hSh hPh hAct hPatch hCs hCp hCc hCentral hQS hQP
    hLinear hFine hVar hEvt hGraph hσ hGap hte hS he μ Φ G
  dsimp only
  intro hPI hIntegral ha hRate EStar FStar XiStar hCaps hTail
  let fb := feedbackCoefficient M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear Cgraph σ*
    (tau q L n/tau q L (n-1)+tau q L n*h L^beta q)
  let fine := fineCoefficient C Cfine Cc Cevt Cs Cp Caction Cpatch Cgraph*(positionRatio q L n)^3
  let impulse := 8*(positionRatio q L n)^2
  let variance := varianceCoefficient C Cgap Cv Cs Cp Caction Cpatch Cgraph*(eta q L n)^2
  let tail := tailCoefficient C Cs Cp Caction Cpatch Cgraph
  have hClock : 0 ≤ tau q L n/tau q L (n-1) := div_nonneg (tau_pos q L n).le (tau_pos q L (n-1)).le
  have hA : 0 ≤ tau q L n*h L^beta q := mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)
  have hp : 0 ≤ positionRatio q L n := (positionRatio_pos q L n).le
  have hFb : 0 ≤ fb := by
    dsimp only [fb,feedbackCoefficient,ActualCoarseAlignedCenterPreliminaryPayment.feedback,
      ActualCoarseCombinedPayment.rowFeedback,ActualCoarseGraphPayment.feedback,ActualCoarsePatchFeedback.feedbackCoefficient]
    have hAbs : 0 ≤ ActualCoarsePatchFeedback.absoluteConstant := by
      unfold ActualCoarsePatchFeedback.absoluteConstant HierarchyCentroidAverage.hessianConstant
      positivity
    positivity
  have hFine0 : 0 ≤ fine := by dsimp only [fine,fineCoefficient];positivity
  have hImpulse : 0 ≤ impulse := by dsimp only [impulse];positivity
  have hVariance : 0 ≤ variance := by dsimp only [variance,varianceCoefficient];positivity
  have hTail0 : 0 ≤ tail := by dsimp only [tail,tailCoefficient];positivity
  have hP0 (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) :
      0 ≤ actualPrice q L κ Λ te M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
        Cfine Cv Cevt Cgraph σ Cgap n μ Φ G Tail s := by
    unfold actualPrice
    rw [price_eq]
    change 0 ≤ fb*actualMaximum q L κ Λ te n μ Φ G s+
      fine*‖ReceiverFineWeightedIntegral.actualDifference q L te n μ Φ s‖+
      impulse*‖ReceiverImpulseWeightedIntegral.actualImpulse q L te n μ Φ s‖+variance+tail*Tail s
    have hE : 0 ≤ actualMaximum q L κ Λ te n μ Φ G s := by unfold actualMaximum coordinateMaximum;positivity
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hFb hE)
      (mul_nonneg hFine0 (norm_nonneg _))) (mul_nonneg hImpulse (norm_nonneg _))) hVariance)
      (mul_nonneg hTail0 (hCaps s hs).2.2.2)
  have hAge : 0 ≤ te/tau q L n := div_nonneg hte (tau_pos q L n).le
  apply hGreen hS (show 0 ≤ fb*EStar+fine*FStar+impulse*XiStar by positivity)
    (show 0 ≤ variance+tail*e from add_nonneg hVariance (mul_nonneg hTail0 he)) hAge hPI hP0
    (show 0 ≤ actualMaximum q L κ Λ te n μ Φ G 0 from by unfold actualMaximum coordinateMaximum;positivity)
    hIntegral ha hRate
  intro s hs
  obtain ⟨hEC,hFC,hXC,_⟩ := hCaps s hs
  unfold actualPrice
  rw [price_eq]
  have hp : 1 ≤ (1+te/tau q L n+s)^m := one_le_pow₀ (by linarith only [hAge,hs.1])
  exact linear_caps (show 0 ≤ weight aRate s from (Real.exp_pos _).le)
    hFb hFine0 hImpulse hVariance hTail0 hp hEC hFC hXC (hTail s hs)

/-- The genuine later-only coarse Euler rows supply the weighted integral client.
No tail or variance guard is used before the actual entry time. -/
theorem from_actual_prefix {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    ∃ W > 0,∀ {q L T te S κ Λ τStar cGap M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
      Cfine Cv Cevt Cgraph σ Cphase Ccompare : ℝ} {n N : ℕ}
    (hcGap : 0 < cGap) (hT : T ≤ 1) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hMean : 0 ≤ CpMean)
    (hCsh : 0 ≤ Csh) (hCph : 0 ≤ Cph) (hAction : 0 ≤ Caction) (hPatch : 0 ≤ Cpatch)
    (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hCc : 0 ≤ Cc) (hCentral : 0 ≤ Ccentral)
    (hQShape : 0 ≤ CqShape) (hQPhase : 0 ≤ CqPhase) (hLinear : 0 ≤ Clinear)
    (hFineC : 0 ≤ Cfine) (hCv : 0 ≤ Cv) (hCevt : 0 ≤ Cevt) (hCgraph : 0 ≤ Cgraph) (hσ : 0 < σ) (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : time te (tau q L n) S ≤ T)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → WeightedWienerSpace.Space ℤ)
    (hAligned : HierarchyMatchedLowerAlignedCenterC1.AlignedCenterData cGap q L T κ Λ ((1/2:ℝ)/4)
      M C (1/2) τStar CpMean (fun _=>N) ConfigurationField.strength μ n G)
    (hActual : ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hPaid : HierarchyQuietSelectedCoarseComparisonC1.PaidFullGradientCoordinateData q L T κ Λ τStar Cy Cfine (fun _=>N) μ n Φ G)
    (hnN : n ≤ N) (hQuiet : QuietOffsetGrowthData q L Cevt N (μ 0))
    (hSlope : HierarchyQuietSelectedCoarseSlopeC1.CurrentGradientPaidSlopeData Cs Cp Cc Ccentral CqShape CqPhase Clinear
      Cfine Csh Cph Caction Cpatch Cy M C q L T κ Λ τStar n N Ω μ Φ G)
    (hGraph : HierarchyQuietSelectedLowerGraphSlopeC1.GraphSlopeData q L T κ Λ σ τStar Cgraph Cy (fun _=>N) μ n Φ G)
    (hFine : HierarchyQuietSelectedCoarseSlopeC1.FineConfigurationData Cc q L T n μ Φ)
    (hClosed : HierarchyQuietSelectedCommonProjectionsC1.ClosedParameterData q L T n μ Φ)
    (hE : ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc (0:ℝ) T))
    (hEta : ∀ j : Fin n, eta q L j ≤ 1) (hClock : ∀ j : Fin n, T/tau q L j ≤ τStar)
    (hBox : ∀ t ∈ Ioo (0:ℝ) T, ∀ (j : Fin (n+1)) h,
      (actualParameters q L (μ h) j (Φ j h) t).1 ∈ smallSaddleBox)
    (hOff : ∀ t ∈ Ioo (0:ℝ) T, ∀ (j : Fin (n+1)) h,
      ‖(actualParameters q L (μ h) j (Φ j h) t).2.2‖ ≤ 1/16)
    (hAxes : ∀ t ∈ Ioo (0:ℝ) T, ∀ (j : Fin (n+1)) h,
      CenteredChart.axesCLM (fun i => center (CanonicalSpatialRescaling.density (d q L j) 1 (μ h j i t)))=
      FullChartSmooth.inverseTuple (actualParameters q L (μ h) j (Φ j h) t))
    (hVar : ∀ s ∈ Ioo (0:ℝ) S, ∀ h : Fin 2,
      (∑ i : Fin 4, variance (μ h n i (time te (tau q L n) s))) ≤ 8*Cv*(a q L n)^2)
    (hPos : ∀ s ∈ Ioo (0:ℝ) S, ∀ h j, j ≤ N → ∀ i,
      ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ h j i (time te (tau q L n) s) x)
    (Tail : ℝ → ℝ) (hTailC : ContinuousOn Tail (Icc (0:ℝ) S))
    (hTail0 : ∀ s ∈ Ioo (0:ℝ) S, 0 ≤ Tail s)
    (hTail : ∀ s ∈ Ioo (0:ℝ) S,
      ActualCoarseAlignedCenterPreliminaryPayment.tail q L (time te (tau q L n) s) (fun _=>N) n μ 16 96 ≤ Tail s),
    let Gap := HierarchyCentroidAverage.hessianConstant cGap/4+12/cGap^3
    let E := actualMaximum q L κ Λ te n μ Φ G
    let P := actualPrice q L κ Λ te M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
      Cfine Cv Cevt Cgraph σ Gap n μ Φ G Tail
    ∀ {e : ℝ} {aRate : ℝ → ℝ}, 0 ≤ e → IntegrableOn aRate (Icc (0:ℝ) S) →
    (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ aRate s) →
    ∀ EStar FStar XiStar : NNReal,
    (∀ s ∈ Ioo (0:ℝ) S,
      weight aRate s*E s ≤ EStar ∧
      weight aRate s*‖ReceiverFineWeightedIntegral.actualDifference q L te n μ Φ s‖ ≤ FStar ∧
      weight aRate s*‖ReceiverImpulseWeightedIntegral.actualImpulse q L te n μ Φ s‖ ≤ XiStar) →
    (∀ s ∈ Ioo (0:ℝ) S,Tail s ≤ e*(1+te/tau q L n+s)^m) →
    let feedback := feedbackCoefficient M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear Cgraph σ*
      (tau q L n/tau q L (n-1)+tau q L n*h L^beta q)
    let fine := fineCoefficient C Cfine Cc Cevt Cs Cp Caction Cpatch Cgraph*(positionRatio q L n)^3
    let impulse := 8*(positionRatio q L n)^2
    let source := varianceCoefficient C Gap Cv Cs Cp Caction Cpatch Cgraph*(eta q L n)^2+
      tailCoefficient C Cs Cp Caction Cpatch Cgraph*e
    ContinuousOn E (Icc 0 S) ∧ ContinuousOn P (Icc 0 S) ∧ IntegrableOn P (Icc 0 S) ∧
    (∀ a ∈ Icc (0:ℝ) S,∀ b ∈ Icc a S,IntervalIntegrable P volume a b ∧
      E b ≤ E a+∫ z in a..b,P z) ∧
    ∀ s ∈ Icc (0:ℝ) S,weight aRate s*E s ≤
      E 0+4*(feedback*EStar+fine*FStar+impulse*XiStar)/lam+source*(1+te/tau q L n)^m*W := by
  obtain ⟨W,hW,hUse⟩ := weighted_from_caps hlam m
  refine ⟨W,hW,?_⟩
  intro q L T te S κ Λ τStar cGap M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
    Cfine Cv Cevt Cgraph σ Cphase Ccompare n N hcGap hT hq hL hScale hM hC hCy hMean hCsh hCph hAction hPatch
    hCs hCp hCc hCentral hQShape hQPhase hLinear hFineC hCv hCevt hCgraph hσ hte hS hEnd
    Ω μ Φ G hAligned hActual hPaid hnN hQuiet hSlope hGraph hFine hClosed hE hEta hClock hBox hOff hAxes hVar hPos
    Tail hTailC hTail0 hTail
  dsimp only
  intro e aRate he ha hRate EStar FStar XiStar hCaps hTailPoly
  let Gap := HierarchyCentroidAverage.hessianConstant cGap/4+12/cGap^3
  have hGap : 0 ≤ Gap := by unfold Gap HierarchyCentroidAverage.hessianConstant;positivity
  obtain ⟨hEC,hPC,_,hRows⟩ := ActualCoarseUnweightedPrefix.on_prefix hcGap hT hq hL hScale
    hM hC hCy hMean hCsh hCph hAction hPatch hCs hCp hCc hCentral hQShape hQPhase hLinear hFineC hCv hCevt hCgraph hσ
    hte hS hEnd Ω μ Φ G hAligned hActual hPaid hnN hQuiet hSlope hGraph hFine hClosed hE hEta hClock
    hBox hOff hAxes hVar hPos Tail hTailC hTail0 hTail
  have hPC' : ContinuousOn (actualPrice q L κ Λ te M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
      Cfine Cv Cevt Cgraph σ Gap n μ Φ G Tail) (Icc 0 S) := hPC
  have hPI : IntegrableOn (actualPrice q L κ Λ te M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
      Cfine Cv Cevt Cgraph σ Gap n μ Φ G Tail) (Icc 0 S) := hPC'.integrableOn_compact isCompact_Icc
  refine ⟨hEC,hPC',hPI,hRows,?_⟩
  apply hUse hM hC hCy hMean hCsh hCph hAction hPatch hCs hCp hCc hCentral hQShape hQPhase hLinear
    hFineC hCv hCevt hCgraph hσ hGap hte hS he μ Φ G hPI
    (fun s hs=>(hRows 0 ⟨le_rfl,hS⟩ s hs).2) ha hRate EStar FStar XiStar
    (fun s hs=>⟨(hCaps s hs).1,(hCaps s hs).2.1,(hCaps s hs).2.2,hTail0 s hs⟩) hTailPoly

end EulerLean.Patch.ReceiverCoarseWeightedIntegral
