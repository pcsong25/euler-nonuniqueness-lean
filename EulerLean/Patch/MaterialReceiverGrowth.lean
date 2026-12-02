import EulerLean.Patch.StoppedReceiverEffectiveRate
import EulerLean.Patch.StoppedWeightedReceiverCrossing

/-! Absolute amplitude and the strict early face in the argument for
(5.22), printed pp. 55–59. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialReceiverGrowth
open Set Filter MeasureTheory Euler Vortex Scales CurrentWeightedDifferenceIntegral ReceiverCoefficient
open scoped ENNReal Topology

/-- A genuine source orbit controls the absolute forcing primitive for
all shorter prefixes and all phases on the original effective weight. -/
theorem absolute_forcing {K a₀ C₀ : ℝ} (u : ℝ → VortexState) (ha₀ : a₀ < 0) (hC₀ : 0 ≤ C₀)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u) :
    ∃ B ≥ (0:ℝ), ∀ {r U : ℝ}, 0 < r → r ≤ 1 → 0 ≤ U → ∀ ψ : ℝ, ∀ a : ℝ → ℝ,
      IntegrableOn a (Icc 0 U) → (∀ s ∈ Icc (0:ℝ) U, lambda/2 ≤ a s) →
      ∀ v ∈ Icc (0:ℝ) U, (∫ s in 0..v, weight a s*|actualForcing u r ψ s|) ≤ B := by
  obtain ⟨W,hW,hWeight⟩ := FullAgeQuadraticWeightedCostHelper.bounds lambda_pos
  refine ⟨4*C₀*W,by positivity,?_⟩
  intro r U hr hr₁ hU ψ a ha hRate v hv
  let f := actualForcing u r ψ
  have haV := ha.mono_set (Icc_subset_Icc le_rfl hv.2)
  have hLow := (ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioo (a:=(0:ℝ)) (b:=v))).mono
    (fun s hs => hRate s ⟨hs.1.le,hs.2.le.trans hv.2⟩)
  obtain ⟨hw,_,hWint,hWprice⟩ := hWeight (s0:=1) (r:=0) hv.1 zero_le_one le_rfl zero_le_one a haV hLow
  have hf : ContinuousOn f (Icc (0:ℝ) v) := (continuousOn_actualForcing ha₀ hr (fun t ht => (hSource.1 t ht).2) ψ).mono Icc_subset_Ici_self
  have hAi := (hw.mul hf.abs).intervalIntegrable_of_Icc (μ:=volume) hv.1
  simp only [zero_mul,zero_add] at hWint hWprice
  have hBi := (intervalIntegrable_iff_integrableOn_Icc_of_le hv.1).mpr hWint
  have hPt (s : ℝ) (hs : s ∈ Icc (0:ℝ) v) : weight a s*|f s| ≤ C₀*(weight a s*(1+s)^2) := by
    have h := ((hSource.2.2.2.2.2.2.2.1 r r hr hr ψ).2.2.2.2.2 s hs.1).2.2.2.2.1
    rw [show r^2/r=r by field_simp] at h
    have hPoly : s+r ≤ (1+s)^2 := by nlinarith only [hr₁,hs.1,sq_nonneg s]
    exact (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hPoly hC₀)) (show 0 ≤ weight a s from (Real.exp_pos _).le)).trans_eq (by ring)
  have hi := intervalIntegral.integral_mono_on hv.1 hAi (hBi.const_mul C₀) hPt
  rw [intervalIntegral.integral_const_mul] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left hWprice hC₀).trans_eq (by ring))

/-- Variation of constants bounds the absolute expanding mode on the
entire receiver interval from the inherited value, the forcing primitive
and the full signed remainder. -/
theorem amplitude {a Δ f R : ℝ → ℝ} {U ε I B J : ℝ} (hU : 0 ≤ U) (hε : 0 < ε)
    (hAC : AbsolutelyContinuousOnInterval Δ 0 U) (ha : IntegrableOn a (Icc 0 U))
    (hf : IntegrableOn f (Icc 0 U)) (hR : IntegrableOn R (Icc 0 U))
    (hD : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 U)), HasDerivAt Δ (a s*Δ s+ε*f s+R s) s)
    (hInit : |Δ 0| ≤ I*ε) (hF : ∀ v ∈ Icc (0:ℝ) U, (∫ s in 0..v, weight a s*|f s|) ≤ B)
    (hError : ∀ v ∈ Icc (0:ℝ) U, (∫ s in 0..v, weight a s*|R s|)/ε ≤ J) :
    ∀ v ∈ Icc (0:ℝ) U, weight a v*|Δ v| ≤ (I+B+J)*ε := by
  have hi : IntegrableOn (fun s => ε*f s+R s) (Icc 0 U) := (hf.const_mul ε).add hR
  obtain ⟨hw,_,hVOC⟩ := StoppedWeightedReceiverCrossing.weighted_identity hU hAC ha hi
    (hD.mono fun s hs => by simpa only [add_assoc] using hs)
  intro v hv
  have hSub : Icc (0:ℝ) v ⊆ Icc 0 U := Icc_subset_Icc le_rfl hv.2
  have hif := (intervalIntegrable_iff_integrableOn_Icc_of_le hv.1).mpr ((hf.continuousOn_mul hw isCompact_Icc).mono_set hSub)
  have hir := (intervalIntegrable_iff_integrableOn_Icc_of_le hv.1).mpr ((hR.continuousOn_mul hw isCompact_Icc).mono_set hSub)
  have hEq := hVOC v hv
  simp_rw [mul_add,show ∀ s,weight a s*(ε*f s)=ε*(weight a s*f s) by intro s; ring] at hEq
  rw [intervalIntegral.integral_add (hif.const_mul ε) hir,intervalIntegral.integral_const_mul] at hEq
  have habs (g : ℝ → ℝ) : |∫ s in 0..v, weight a s*g s| ≤ ∫ s in 0..v, weight a s*|g s| := by
    have hh := intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=fun s => weight a s*g s) hv.1
    have hwAbs (s : ℝ) : |weight a s|=weight a s := abs_of_nonneg (Real.exp_pos _).le
    simpa only [abs_mul,hwAbs] using hh
  have hRabs := (habs R).trans ((div_le_iff₀ hε).mp (hError v hv))
  have hFabs := (habs f).trans (hF v hv)
  have hAv : |weight a v|=weight a v := abs_of_nonneg (Real.exp_pos _).le
  rw [←hAv,←abs_mul,hEq]
  apply (abs_add_le _ _).trans
  have hsum := (abs_add_le (ε*(∫ s in 0..v, weight a s*f s)) (∫ s in 0..v, weight a s*R s)).trans (add_le_add le_rfl hRabs)
  rw [abs_mul,abs_of_pos hε] at hsum
  nlinarith only [hInit,hsum,mul_le_mul_of_nonneg_left hFabs hε.le]

/-- A fixed time before entrance costs only a fixed exponential in the
true upper rate. The uniform signal scale then gives a strict early face
at every receiver, including the stage origin. -/
theorem early_face {q A M ent hStar : ℝ} (hq : 3 ≤ q) (hA : 0 ≤ A) (hM : 0 ≤ M) (hhStar : 0 < hStar) :
    ∀ᶠ L : ℝ in atTop, ∀ (k : ℕ) (U : ℝ), 0 ≤ U → ∀ a Δ : ℝ → ℝ,
    IntegrableOn a (Icc 0 U) → (∀ s ∈ Icc (0:ℝ) U, a s ≤ M) →
    (∀ s ∈ Icc (0:ℝ) U, weight a s*|Δ s| ≤ A*epsilon q L k) →
    ∀ s ∈ Icc (0:ℝ) (min ent U), |Δ s| < hStar := by
  let C := Real.exp (M*ent)*A
  have hC : 0 ≤ C := mul_nonneg (Real.exp_pos _).le hA
  filter_upwards [EarlyReceiverClock.eventually_pay (M:=0) (c:=1) hq zero_lt_one (by norm_num) hC (half_pos hhStar) 0 0,
    eventually_gt_atTop (0:ℝ)] with L hPay hL
  intro k U hU a Δ ha hRate hUpper s hs
  have hsU : s ∈ Icc (0:ℝ) U := ⟨hs.1,hs.2.trans (min_le_right _ _)⟩
  have hInt := intervalIntegral.integral_mono_on hs.1 ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
    (ha.mono_set (Icc_subset_Icc le_rfl hsU.2))) intervalIntegrable_const (fun t ht => hRate t ⟨ht.1,ht.2.trans hsU.2⟩)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] at hInt
  have hExp := Real.exp_le_exp.mpr (hInt.trans (mul_le_mul_of_nonneg_left (hs.2.trans (min_le_left _ _)) hM))
  have hEq : Real.exp (∫ t in 0..s, a t)*weight a s=1 := by unfold weight; rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hw : 0 ≤ ReferenceBox.width q L k := add_nonneg (mul_nonneg (tau_pos q L k).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hID : 0 ≤ (D q L k)⁻¹ := inv_nonneg.mpr (D_pos hL q k).le
  have hp := (hPay k).2.1.trans (hPay k).2.2
  simp only [pow_zero,zero_mul,Real.exp_zero,one_mul,mul_one] at hp
  calc
    |Δ s| = Real.exp (∫ t in 0..s, a t)*(weight a s*|Δ s|) := by rw [←mul_assoc,hEq,one_mul]
    _ ≤ Real.exp (M*ent)*(A*epsilon q L k) := mul_le_mul hExp (hUpper s hsU) (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (Real.exp_pos _).le
    _ = C*epsilon q L k := by dsimp only [C]; ring
    _ ≤ C*(epsilon q L k+ReferenceBox.width q L k+(D q L k)⁻¹) := mul_le_mul_of_nonneg_left (by linarith only [hw,hID]) hC
    _ ≤ hStar/2 := hp
    _ < hStar := half_lt_self hhStar

end EulerLean.Patch.MaterialReceiverGrowth
