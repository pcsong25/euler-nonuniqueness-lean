import EulerLean.Foundation.IntegratedGronwall
import EulerLean.Foundation.CurrentWeightedDifferenceIntegral
import EulerLean.Patch.StoppedWeightedReceiverCrossing

/-! Printed56--57 scalar triangular absorption. The phase row retains
its order-one dependence on shape. Only its feedback is small. Actual
Euler differential rows and their common stopped availability remain
separate suppliers; no desired (5.24) certificate is introduced. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverTriangularAbsorption
open Set Filter MeasureTheory CurrentWeightedDifferenceIntegral
open scoped Topology

/-- Literal two weighted rows, with the phase coupling C unchanged. -/
theorem weighted_rows {C δ e ε U A P : ℝ}
    (hC : 1 ≤ C) (hδ : 0 ≤ δ) (he : 0 ≤ e) (hε : 0 ≤ ε) (hεe : ε ≤ e)
    (hU : 0 ≤ U) (hA0 : 0 ≤ A) (hP0 : 0 ≤ P)
    (hSmall : C*δ*(1+2*C) ≤ 1/4)
    (hAux : A ≤ C*e+C*δ*(ε*U+A+P))
    (hPhase : P ≤ C*(e+ε*U+A)+C*δ*P) :
    A ≤ 8*(C+1)^2*e*(1+U) ∧ P ≤ 8*(C+1)^2*e*(1+U) := by
  let d := C*δ
  let γ := d*(1+2*C)
  let F := e+ε*U
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hd : 0 ≤ d := mul_nonneg hC0 hδ
  have hγ : γ ≤ 1/4 := hSmall
  have hdγ : d ≤ γ := by dsimp only [γ];nlinarith only [mul_nonneg hd hC0]
  have hdSmall : d ≤ 1/4 := hdγ.trans hγ
  have hF : 0 ≤ F := add_nonneg he (mul_nonneg hε hU)
  have hCeF : C*e ≤ C*F := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hε hU)) hC0
  have hSelfP : d*P ≤ P/4 := by nlinarith only [mul_le_mul_of_nonneg_right hdSmall hP0]
  have hP : P ≤ 2*C*(F+A) := by
    change P ≤ C*(F+A)+d*P at hPhase
    have hpSource : 0 ≤ C*(F+A) := mul_nonneg hC0 (add_nonneg hF hA0)
    nlinarith only [hPhase,hSelfP,hpSource]
  have hA : A ≤ C*e+γ*(F+A) := by
    have hSub := mul_le_mul_of_nonneg_left hP hd
    have hRest : d*(ε*U+A+2*C*(F+A)) ≤ γ*(F+A) := by
      have hh : γ*(F+A)-d*(ε*U+A+2*C*(F+A))=d*e := by dsimp only [γ,F];ring
      nlinarith only [hh,mul_nonneg hd he]
    change A ≤ C*e+d*(ε*U+A+P) at hAux
    nlinarith only [hAux,hSub,hRest]
  have hA' : A ≤ (2*C+1)*F := by
    have hh := mul_le_mul_of_nonneg_right hγ (add_nonneg hF hA0)
    nlinarith only [hA,hh,hCeF,mul_nonneg hC0 hF,hF]
  have hP' : P ≤ (2*C*(2*C+2))*F := by
    have hh := mul_le_mul_of_nonneg_left hA' (mul_nonneg (by norm_num : (0:ℝ)≤2) hC0)
    nlinarith only [hP,hh]
  have hTarget : F ≤ e*(1+U) := by
    have hh := mul_le_mul_of_nonneg_right hεe hU
    dsimp only [F]
    nlinarith only [hh]
  have hAe : 2*C+1 ≤ 8*(C+1)^2 := by nlinarith only [hC,sq_nonneg C]
  have hPe : 2*C*(2*C+2) ≤ 8*(C+1)^2 := by nlinarith only [hC,sq_nonneg C]
  constructor
  · exact (hA'.trans (mul_le_mul_of_nonneg_right hAe hF)).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hTarget (by positivity : 0≤8*(C+1)^2))
  · exact (hP'.trans (mul_le_mul_of_nonneg_right hPe hF)).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hTarget (by positivity : 0≤8*(C+1)^2))

/-- Literal unweighted source rows. The CT*Y phase coupling is retained;
only delta*(2+CT) and B*T² are required small. -/
theorem unweighted_rows {C T e B δ h X Y P : ℝ}
    (hC : 1 ≤ C) (hT : 1 ≤ T) (he : 0 ≤ e) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hh : 0 ≤ h) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hP0 : 0 ≤ P)
    (hFeedback : δ*(2+C*T) ≤ 1/4) (hBT : 16*C^2*B*T^2 ≤ 1)
    (hY : Y ≤ C*e*T^5+δ*(h+Y+P+X))
    (hP : P ≤ C*T*(h+Y)+C*e*T^5+δ*(Y+P+X))
    (hX : X ≤ C*e*T^5+C*B*T*(h+Y+P)+δ*X) :
    X ≤ 16*C^2*(e*T^5+B*T^4*h) := by
  let E := C*e*T^5
  let A := Y+P
  let γ := δ*(2+C*T)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hCT : 1 ≤ C*T := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hT),hC,hT]
  have hE0 : 0 ≤ E := mul_nonneg (mul_nonneg hC0 he) (pow_nonneg hT0 5)
  have hA0 : 0 ≤ A := add_nonneg hY0 hP0
  have hγ0 : 0 ≤ γ := mul_nonneg hδ (by nlinarith only [hCT])
  have hγ : γ ≤ 1/4 := hFeedback
  have hδγ : δ ≤ γ := by dsimp only [γ];nlinarith only [mul_nonneg hδ (zero_le_one.trans hCT),hδ]
  have hδ1 : δ ≤ 1 := (hδγ.trans hγ).trans (by norm_num)
  have hY' : Y ≤ E+δ*h+δ*A+δ*X := by
    change Y ≤ E+δ*(h+Y+P+X) at hY
    dsimp only [A]
    nlinarith only [hY]
  have hSum : A ≤ 2*E+C*T*(h+Y)+δ*h+2*δ*(A+X) := by
    change P ≤ C*T*(h+Y)+E+δ*(Y+P+X) at hP
    dsimp only [A]
    nlinarith only [hY',hP]
  have hSub := mul_le_mul_of_nonneg_left hY' (mul_nonneg hC0 hT0)
  have hCombined : A ≤ (2+C*T)*E+(C*T+δ+C*T*δ)*h+γ*(A+X) := by
    dsimp only [γ]
    nlinarith only [hSum,hSub]
  have hCoeffE : 2+C*T ≤ 3*C*T := by nlinarith only [hCT]
  have hCoeffH : C*T+δ+C*T*δ ≤ 3*C*T := by
    have hm := mul_le_mul_of_nonneg_left hδ1 (mul_nonneg hC0 hT0)
    nlinarith only [hm,hδ1,hCT]
  have hCombined' : A ≤ 3*C*T*E+3*C*T*h+γ*A+γ*X := by
    have h1 := mul_le_mul_of_nonneg_right hCoeffE hE0
    have h2 := mul_le_mul_of_nonneg_right hCoeffH hh
    nlinarith only [hCombined,h1,h2]
  have hA : A ≤ 6*C*T*E+6*C*T*h+2*γ*X := by
    have hSelf := mul_le_mul_of_nonneg_right hγ hA0
    have hSource : 0 ≤ C*T*E+C*T*h := by positivity
    have hFeedbackX := mul_nonneg hγ0 hX0
    nlinarith only [hCombined',hSelf,hSource,hFeedbackX]
  have hT2 : 1 ≤ T^2 := by nlinarith only [hT]
  have hT12 : T ≤ T^2 := by nlinarith only [hT]
  have hC2 : C ≤ C^2 := by nlinarith only [hC]
  have hCBT : C*B*T ≤ 1/16 := by
    have h1 := mul_le_mul_of_nonneg_left hT12 (mul_nonneg hC0 hB)
    have h2 := mul_le_mul_of_nonneg_right hC2 (mul_nonneg hB (pow_nonneg hT0 2))
    nlinarith only [hBT,h1,h2]
  have hSmallE : 6*C^2*B*T^2 ≤ 1/2 := by nlinarith only [hBT]
  have hSmallX : 2*C*B*T*γ+δ ≤ 1/2 := by
    have h1 := mul_le_mul_of_nonneg_left hγ (mul_nonneg (by norm_num : (0:ℝ)≤2)
      (mul_nonneg (mul_nonneg hC0 hB) hT0))
    nlinarith only [h1,hCBT,hδγ,hγ]
  have hX' : X ≤ E+7*C^2*B*T^2*h+6*C^2*B*T^2*E+(2*C*B*T*γ+δ)*X := by
    change X ≤ E+C*B*T*(h+Y+P)+δ*X at hX
    have hMul := mul_le_mul_of_nonneg_left hA
      (mul_nonneg (mul_nonneg hC0 hB) hT0)
    have hExpand : C*B*T*h+6*C^2*B*T^2*h ≤ 7*C^2*B*T^2*h := by
      have h1 := mul_le_mul_of_nonneg_right hCT (mul_nonneg (mul_nonneg (mul_nonneg hC0 hB) hT0) hh)
      nlinarith only [h1]
    dsimp only [A] at hMul
    nlinarith only [hX,hMul,hExpand]
  have hXbound : X ≤ 3*E+14*C^2*B*T^2*h := by
    have h1 := mul_le_mul_of_nonneg_right hSmallE hE0
    have h2 := mul_le_mul_of_nonneg_right hSmallX hX0
    nlinarith only [hX',h1,h2]
  have hT24 : T^2 ≤ T^4 := by nlinarith only [mul_le_mul_of_nonneg_left hT2 (pow_nonneg hT0 2)]
  have hFirst : 3*E ≤ 16*C^2*(e*T^5) := by
    have hCoeff : 3*C ≤ 16*C^2 := by nlinarith only [hC2,hC]
    simpa only [E,mul_assoc] using mul_le_mul_of_nonneg_right hCoeff (mul_nonneg he (pow_nonneg hT0 5))
  have hSecond : 14*C^2*B*T^2*h ≤ 16*C^2*(B*T^4*h) := by
    have h1 := mul_le_mul_of_nonneg_left hT24 (by positivity : 0 ≤ 14*C^2*B*h)
    have h2 : 0 ≤ C^2*B*T^4*h := by positivity
    nlinarith only [h1,h2]
  exact hXbound.trans ((add_le_add hFirst hSecond).trans_eq (by ring))

/-- The original weight ratio, from true L1 coefficient and prefix additivity. -/
theorem original_weight_ratio {a : ℝ → ℝ} {S lam v s : ℝ}
    (hS : 0 ≤ S) (ha : IntegrableOn a (Icc (0:ℝ) S))
    (hRate : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 S)), lam/2 ≤ a t)
    (hv : v ∈ Icc (0:ℝ) S) (hs : s ∈ Icc (0:ℝ) S) (hvs : v ≤ s) :
    weight a s/weight a v ≤ Real.exp (-(lam/2)*(s-v)) := by
  have hai := (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr ha
  have h0v : IntervalIntegrable a volume 0 v := hai.mono_set (by
    rw [uIcc_of_le hv.1,uIcc_of_le hS];exact Icc_subset_Icc le_rfl hv.2)
  have hvsi : IntervalIntegrable a volume v s := hai.mono_set (by
    rw [uIcc_of_le hvs,uIcc_of_le hS];exact Icc_subset_Icc hv.1 hs.2)
  have hAdd := intervalIntegral.integral_add_adjacent_intervals h0v hvsi
  have hRatio : weight a s/weight a v=Real.exp (-(∫ t in v..s,a t)) := by
    dsimp only [weight]
    rw [←Real.exp_sub]
    congr 1
    linarith only [hAdd]
  have hRate' : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Icc 0 S)),lam/2 ≤ a t := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hRate
  have hLower : (lam/2)*(s-v) ≤ ∫ t in v..s,a t := by
    have hh := intervalIntegral.integral_mono_ae_restrict hvs intervalIntegrable_const hvsi
      (hRate'.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc hv.1 hs.2) le_rfl)))
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hh
  rw [hRatio]
  apply Real.exp_le_exp.mpr
  linarith only [hLower]

/-- Source(5.25) for any signed genuine L1 forcing. No derivative of an L1
forcing and no desired convolution/weighted inequality is supplied. -/
theorem weighted_convolution_exact {a F : ℝ → ℝ} {S lam μ M : ℝ}
    (hS : 0 ≤ S) (hlam : 0 < lam) (hμ : μ ≤ lam/4) (hM : 0 ≤ M)
    (ha : IntegrableOn a (Icc (0:ℝ) S)) (hF : IntegrableOn F (Icc (0:ℝ) S))
    (hRate : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ a t)
    (hBound : ∀ t ∈ Icc (0:ℝ) S, weight a t*|F t| ≤ M) :
    ∀ s ∈ Icc (0:ℝ) S,
      IntervalIntegrable (fun v => Real.exp (μ*(s-v))*F v) volume 0 s ∧
      weight a s*|∫ v in 0..s,Real.exp (μ*(s-v))*F v| ≤ M/(lam/2-μ) := by
  intro s hs
  let l := lam/2-μ
  have hl : 0 < l := by dsimp only [l];linarith only [hlam,hμ]
  let G := fun v => Real.exp (μ*(s-v))*F v
  let K := fun v => Real.exp (-l*(s-v))
  have hFI : IntervalIntegrable F volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (hF.mono_set (Icc_subset_Icc le_rfl hs.2))
  have hEC : Continuous (fun v : ℝ => Real.exp (μ*(s-v))) := by fun_prop
  have hGI : IntervalIntegrable G volume 0 s := hFI.continuousOn_mul hEC.continuousOn
  have hKC : Continuous K := by dsimp only [K];fun_prop
  have hKI : IntervalIntegrable K volume 0 s := hKC.intervalIntegrable 0 s
  have hPoint (v : ℝ) (hv : v ∈ Icc (0:ℝ) s) : weight a s*|G v| ≤ M*K v := by
    have hvS : v ∈ Icc (0:ℝ) S := ⟨hv.1,hv.2.trans hs.2⟩
    have hr := original_weight_ratio hS ha hRate hvS hs hv.2
    have hw : 0 < weight a v := Real.exp_pos _
    have hProd := mul_le_mul hr (hBound v hvS)
      (mul_nonneg hw.le (abs_nonneg _)) (Real.exp_pos _).le
    have hE := mul_le_mul_of_nonneg_right hProd (Real.exp_pos (μ*(s-v))).le
    have hAlg : weight a s*|G v|=
        (weight a s/weight a v)*(weight a v*|F v|)*Real.exp (μ*(s-v)) := by
      dsimp only [G]
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      field_simp [hw.ne']
    have hExp : Real.exp (-(lam/2)*(s-v))*Real.exp (μ*(s-v)) = K v := by
      rw [←Real.exp_add]
      congr 1
      dsimp only [K,l]
      ring
    calc
      _ ≤ (Real.exp (-(lam/2)*(s-v))*M)*Real.exp (μ*(s-v)) := by rw [hAlg];exact hE
      _ = M*(Real.exp (-(lam/2)*(s-v))*Real.exp (μ*(s-v))) := by ring
      _ = M*K v := by rw [hExp]
  have hD (v : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (-l*(s-z))/l) (K v) v := by
    have hd : HasDerivAt (fun z : ℝ => -l*(s-z)) l v := by
      simpa only [neg_mul,mul_neg,mul_one,neg_neg,id_eq] using ((hasDerivAt_id v).const_sub s).const_mul (-l)
    simpa only [mul_div_cancel_right₀ _ hl.ne'] using hd.exp.div_const l
  have hIntegral : (∫ v in 0..s,K v) ≤ 1/l := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hD v) hKI
    rw [he]
    simp only [sub_self,mul_zero,Real.exp_zero]
    exact sub_le_self _ (div_nonneg (Real.exp_pos _).le hl.le)
  have hAbs := intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=G) hs.1
  have hCompare := intervalIntegral.integral_mono_on hs.1
    (hGI.abs.const_mul (weight a s)) (hKI.const_mul M) hPoint
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hCompare
  refine ⟨hGI,?_⟩
  calc
    _ ≤ weight a s*(∫ v in 0..s,|G v|) :=
      mul_le_mul_of_nonneg_left hAbs (Real.exp_pos _).le
    _ ≤ M*(∫ v in 0..s,K v) := hCompare
    _ ≤ M*(1/l) := mul_le_mul_of_nonneg_left hIntegral hM
    _ = M/(lam/2-μ) := by dsimp only [l];ring

/-- The source's conservative constant, valid also for stable/neutral rows. -/
theorem weighted_convolution {a F : ℝ → ℝ} {S lam μ M : ℝ}
    (hS : 0 ≤ S) (hlam : 0 < lam) (hμ : μ ≤ lam/4) (hM : 0 ≤ M)
    (ha : IntegrableOn a (Icc (0:ℝ) S)) (hF : IntegrableOn F (Icc (0:ℝ) S))
    (hRate : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ a t)
    (hBound : ∀ t ∈ Icc (0:ℝ) S, weight a t*|F t| ≤ M) :
    ∀ s ∈ Icc (0:ℝ) S,
      IntervalIntegrable (fun v => Real.exp (μ*(s-v))*F v) volume 0 s ∧
      weight a s*|∫ v in 0..s,Real.exp (μ*(s-v))*F v| ≤ 4*M/lam := by
  intro s hs
  obtain ⟨hI,hB⟩ := weighted_convolution_exact hS hlam hμ hM ha hF hRate hBound s hs
  refine ⟨hI,hB.trans ?_⟩
  have hl : 0 < lam/4 := by positivity
  have hCompare : lam/4 ≤ lam/2-μ := by linarith only [hμ]
  exact (div_le_div_of_nonneg_left hM hl hCompare).trans_eq (by field_simp)

/-- A genuine scalar AC/AE row, with any variable stable/neutral/small
positive coefficient b. The forcing is an actual L1 function and the
initial value is retained; no incoming convolution formula is needed. -/
theorem weighted_linear_row {a b x F : ℝ → ℝ} {S lam M : ℝ}
    (hS : 0 ≤ S) (hlam : 0 < lam) (hM : 0 ≤ M)
    (ha : IntegrableOn a (Icc (0:ℝ) S)) (hb : IntegrableOn b (Icc (0:ℝ) S))
    (hx : AbsolutelyContinuousOnInterval x 0 S) (hF : IntegrableOn F (Icc (0:ℝ) S))
    (hRate : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ a t)
    (hSmallRate : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 S)),b t ≤ lam/4)
    (hD : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt x (b t*x t+F t) t)
    (hBound : ∀ t ∈ Icc (0:ℝ) S,weight a t*|F t| ≤ M) :
    ∀ s ∈ Icc (0:ℝ) S,weight a s*|x s| ≤ |x 0|+4*M/lam := by
  let c := a-b
  let G := fun t => weight b t*F t
  have hc : IntegrableOn c (Icc (0:ℝ) S) := ha.sub hb
  have hRateC : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 S)),(lam/2)/2 ≤ c t := by
    filter_upwards [hRate,hSmallRate] with t hat hbt
    dsimp only [c,Pi.sub_apply]
    linarith only [hat,hbt]
  obtain ⟨_,hG,hVOC⟩ := StoppedWeightedReceiverCrossing.weighted_identity hS hx hb hF hD
  have hProduct (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : weight c s*weight b s=weight a s := by
    have hSub : Icc (0:ℝ) s ⊆ Icc 0 S := Icc_subset_Icc le_rfl hs.2
    have hai := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (ha.mono_set hSub)
    have hbi := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hb.mono_set hSub)
    dsimp only [c,weight,Pi.sub_apply]
    rw [←Real.exp_add,intervalIntegral.integral_sub hai hbi]
    congr 1
    ring
  have hBoundG (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : weight c s*|G s| ≤ M := by
    dsimp only [G]
    rw [abs_mul,abs_of_pos (show 0 < weight b s from Real.exp_pos _),←mul_assoc,hProduct s hs]
    exact hBound s hs
  intro s hs
  have hGain := (weighted_convolution_exact hS (half_pos hlam) (by linarith only [hlam] : (0:ℝ)≤(lam/2)/4)
    hM hc hG hRateC hBoundG s hs).2
  simp only [zero_mul,Real.exp_zero,one_mul,sub_zero] at hGain
  have hGain' : weight c s*|∫ v in 0..s,G v| ≤ 4*M/lam :=
    hGain.trans_eq (by field_simp; ring)
  have hRatio := original_weight_ratio hS hc hRateC ⟨le_rfl,hS⟩ hs hs.1
  have hw : weight c s ≤ 1 := by
    simp only [weight,intervalIntegral.integral_same,neg_zero,Real.exp_zero,div_one,sub_zero] at hRatio
    exact hRatio.trans (Real.exp_le_one_iff.mpr (by nlinarith only [hlam,hs.1]))
  calc
    _ = weight c s*|weight b s*x s| := by
      rw [abs_mul,abs_of_pos (show 0 < weight b s from Real.exp_pos _),←mul_assoc,hProduct s hs]
    _ = weight c s*|x 0+∫ v in 0..s,G v| := by rw [hVOC s hs]
    _ ≤ weight c s*|x 0|+weight c s*|∫ v in 0..s,G v| := by
      have hh := mul_le_mul_of_nonneg_left (abs_add_le (x 0) (∫ v in 0..s,G v)) (show 0 ≤ weight c s from (Real.exp_pos _).le)
      simpa only [mul_add] using hh
    _ ≤ |x 0|+4*M/lam := add_le_add
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (abs_nonneg (x 0))) hGain'

/-- Two actual scalar AC rows yield their weighted bounds. The maxima are
constructed from genuine continuous paths on the closed interval, not
provided as a growth certificate. Coefficients b,d may vary in time. -/
theorem coupled_linear_rows {a b d x p F G : ℝ → ℝ} {S lam C δ e ε U : ℝ}
    (hS : 0 ≤ S) (hlam : 0 < lam) (hC : 1 ≤ C) (hδ : 0 ≤ δ)
    (he : 0 ≤ e) (hε : 0 ≤ ε) (hεe : ε ≤ e) (hU : 0 ≤ U)
    (hSmall : (C*(1+4/lam))*δ*(1+2*(C*(1+4/lam))) ≤ 1/4)
    (ha : IntegrableOn a (Icc (0:ℝ) S))
    (hb : IntegrableOn b (Icc (0:ℝ) S)) (hd : IntegrableOn d (Icc (0:ℝ) S))
    (hx : AbsolutelyContinuousOnInterval x 0 S) (hp : AbsolutelyContinuousOnInterval p 0 S)
    (hF : IntegrableOn F (Icc (0:ℝ) S)) (hG : IntegrableOn G (Icc (0:ℝ) S))
    (hRate : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ a t)
    (hSmallB : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 S)),b t ≤ lam/4)
    (hSmallD : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 S)),d t ≤ lam/4)
    (hDX : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt x (b t*x t+F t) t)
    (hDP : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt p (d t*p t+G t) t)
    (hX0 : |x 0| ≤ C*e) (hP0 : |p 0| ≤ C*e)
    (hFX : ∀ t ∈ Icc (0:ℝ) S, weight a t*|F t| ≤
      C*e+C*δ*(ε*U+weight a t*|x t|+weight a t*|p t|))
    (hFP : ∀ t ∈ Icc (0:ℝ) S, weight a t*|G t| ≤
      C*(e+ε*U+weight a t*|x t|)+C*δ*(weight a t*|p t|)) :
    let K := C*(1+4/lam)
    ∀ t ∈ Icc (0:ℝ) S,
      weight a t*|x t| ≤ 8*(K+1)^2*e*(1+U) ∧
      weight a t*|p t| ≤ 8*(K+1)^2*e*(1+U) := by
  let J := 4/lam
  let K := C*(1+J)
  have hJ : 0 ≤ J := div_nonneg (by norm_num) hlam.le
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hCK : C ≤ K := by dsimp only [K];nlinarith only [mul_nonneg hC0 hJ]
  have hK : 1 ≤ K := hC.trans hCK
  have hJK : J*C ≤ K := by dsimp only [K];nlinarith only [hC0]
  have haI := (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr ha
  have hwAC : AbsolutelyContinuousOnInterval (weight a) 0 S := IntegratedGronwall.absolutelyContinuous_exp
    (haI.absolutelyContinuousOnInterval_intervalIntegral (c:=0) (by simp)).neg
  have hw : ContinuousOn (weight a) (Icc (0:ℝ) S) := hwAC.continuousOn.mono Icc_subset_uIcc
  have hxC := hw.mul ((hx.continuousOn.mono Icc_subset_uIcc).abs)
  have hpC := hw.mul ((hp.continuousOn.mono Icc_subset_uIcc).abs)
  obtain ⟨tx,htx,hMaxX⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hS) hxC
  obtain ⟨tp,htp,hMaxP⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hS) hpC
  let A := weight a tx*|x tx|
  let P := weight a tp*|p tp|
  have hA0 : 0 ≤ A := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hP0' : 0 ≤ P := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hAX (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) : weight a t*|x t| ≤ A := hMaxX ht
  have hPP (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) : weight a t*|p t| ≤ P := hMaxP ht
  let MX := C*e+C*δ*(ε*U+A+P)
  let MP := C*(e+ε*U+A)+C*δ*P
  have hMX : 0 ≤ MX := by dsimp only [MX];positivity
  have hMP : 0 ≤ MP := by dsimp only [MP];positivity
  have hFX' (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) : weight a t*|F t| ≤ MX := by
    have hState : ε*U+weight a t*|x t|+weight a t*|p t| ≤ ε*U+A+P := by
      linarith only [hAX t ht,hPP t ht]
    have hCost := mul_le_mul_of_nonneg_left hState (mul_nonneg hC0 hδ)
    dsimp only [MX]
    linarith only [hFX t ht,hCost]
  have hFP' (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) : weight a t*|G t| ≤ MP := by
    have hState : e+ε*U+weight a t*|x t| ≤ e+ε*U+A := by linarith only [hAX t ht]
    have h1 := mul_le_mul_of_nonneg_left hState hC0
    have h2 := mul_le_mul_of_nonneg_left (hPP t ht) (mul_nonneg hC0 hδ)
    dsimp only [MP]
    linarith only [hFP t ht,h1,h2]
  have hAXrow := weighted_linear_row hS hlam hMX ha hb hx hF hRate hSmallB hDX hFX' tx htx
  have hPProw := weighted_linear_row hS hlam hMP ha hd hp hG hRate hSmallD hDP hFP' tp htp
  have hAux : A ≤ K*e+K*δ*(ε*U+A+P) := by
    have h0 := add_le_add_right hX0 (J*MX)
    have h1 := mul_le_mul_of_nonneg_right hJK (mul_nonneg hδ (by positivity : 0≤ε*U+A+P))
    have h2 := mul_le_mul_of_nonneg_right hCK (mul_nonneg hδ (by positivity : 0≤ε*U+A+P))
    change A ≤ |x 0|+4*MX/lam at hAXrow
    have hEq : 4*MX/lam=J*MX := by dsimp only [J];ring
    rw [hEq] at hAXrow
    dsimp only [MX,K] at *
    nlinarith only [hAXrow,h0,h1,h2]
  have hPhase : P ≤ K*(e+ε*U+A)+K*δ*P := by
    have h0 : C*e ≤ C*(e+ε*U+A) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      linarith only [mul_nonneg hε hU,hA0]
    have h1 := mul_le_mul_of_nonneg_right hJK (mul_nonneg hδ hP0')
    change P ≤ |p 0|+4*MP/lam at hPProw
    have hEq : 4*MP/lam=J*MP := by dsimp only [J];ring
    rw [hEq] at hPProw
    dsimp only [MP,K] at *
    nlinarith only [hPProw,hP0,h0,h1]
  obtain ⟨hA,hP⟩ := weighted_rows hK hδ he hε hεe hU hA0 hP0' hSmall hAux hPhase
  dsimp only
  intro t ht
  exact ⟨(hAX t ht).trans hA,(hPP t ht).trans hP⟩

/-- The weighted feedback threshold is fixed before every small source
quantity, interval, index, cutoff and actual row. -/
theorem fixed_weighted_threshold {C : ℝ} (hC : 1 ≤ C) :
    ∃ δ₀ > 0, ∀ δ ∈ Icc (0:ℝ) δ₀, C*δ*(1+2*C) ≤ 1/4 := by
  let δ₀ := 1/(8*(C+1)*(1+2*C))
  have hDen : 0 < 8*(C+1)*(1+2*C) := by positivity
  refine ⟨δ₀,div_pos zero_lt_one hDen,?_⟩
  intro δ hδ
  have hCap := (le_div_iff₀ hDen).mp hδ.2
  have hRest : 0 ≤ δ*(1+2*C) := mul_nonneg hδ.1 (by linarith only [hC])
  nlinarith only [hCap,hRest]

/-- An explicit delta*T cap pays the only unweighted phase feedback.
There is no smallness condition on the CT shape-to-phase row itself. -/
theorem unweighted_feedback_of_cap {C T δ : ℝ}
    (hC : 0 ≤ C) (hT : 1 ≤ T) (hδ : 0 ≤ δ)
    (hCap : 16*(C+1)*δ*T ≤ 1) : δ*(2+C*T) ≤ 1/4 := by
  have hOne := mul_le_mul_of_nonneg_left hT hδ
  have hPos : 0 ≤ C*δ*T := mul_nonneg (mul_nonneg hC hδ) (zero_le_one.trans hT)
  nlinarith only [hCap,hOne,hPos]

end EulerLean.Patch.ReceiverTriangularAbsorption
