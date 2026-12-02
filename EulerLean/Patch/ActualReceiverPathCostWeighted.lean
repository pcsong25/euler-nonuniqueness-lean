import EulerLean.Patch.ActualReceiverCenteredPaths
import EulerLean.Patch.WeightedUpperGradientSmall
import EulerLean.Scales.EarlyReceiverClock

/-! Weighted payment of the actual nonlinear path cost on the original
receiver clock. The quiet budget times the true chart difference is retained. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualReceiverPathCostWeighted
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open CurrentWeightedDifferenceIntegral SourceNormalizationJetsC1
open ActualReceiverCenteredPaths DifferingReceiverCenteredFields
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedLowerCoordinateC1
open scoped Topology

/-- The same full-age scale price, before paying the actual chart loss. -/
def price (Wg Wm q L E K Cp Cg Cgeometry CI CB C₀ te : ℝ) (k : ℕ) : ℝ :=
  Wg*|UpperGradientMaterialMeans.gradientCoefficient K Cp Cg Cgeometry CI CB C₀| *
    (1+te/tau q L k)^6*WeightedUpperGradientEnvelope.cost q L E k+
    24576*Wm*(C₀+4)*(1+te/tau q L k)*(tau q L k*h L^beta q+(D q L k)⁻¹)

private theorem error_nonneg {q L E s : ℝ} (k : ℕ) (hL : 0 < L) (hE : 0 ≤ E) (hs : 0 ≤ s) :
    0 ≤ UpperGradientMaterialMeans.errorSize q L E s k := by
  dsimp only [UpperGradientMaterialMeans.errorSize]
  have hD := D_pos hL q k
  have hr := timeRatio_pos q L k
  have hτ := tau_pos q L k
  have hh := h_pos L
  have hσ := sigma_pos q L k
  have hΓ := Gamma_pos q L (k+1)
  have hΓ' := Gamma_pos q L k
  have hρ := radialRatio_pos L k
  have hρ' := radialRatio_pos L (k+1)
  positivity

private theorem receiver_error {lam : ℝ} (hlam : 0 < lam) :
    ∃ Wg > 0, ∃ Wm > 0, ∀ {q L E K Cp Cg Cgeometry CI CB C₀ te U : ℝ} (k : ℕ),
      3 ≤ q → 0 < L → 0 ≤ E → 0 ≤ C₀ → 0 ≤ te → 0 ≤ U →
      ∀ a : ℝ → ℝ, IntegrableOn a (Icc 0 U) →
      (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 U)), lam/2 ≤ a s) →
      WeightedPhysicalGradientTails.Weighted a
        (receiverError q L E K Cp Cg Cgeometry CI CB C₀ te k) U
        (price Wg Wm q L E K Cp Cg Cgeometry CI CB C₀ te k) := by
  obtain ⟨Wg,hWg,hG⟩ := WeightedUpperGradientEnvelope.bound hlam
  obtain ⟨Wm,hWm,hMoment⟩ := WeightedUpperGradientEnvelope.moment hlam 1
  refine ⟨Wg,hWg,Wm,hWm,?_⟩
  intro q L E K Cp Cg Cgeometry CI CB C₀ te U k hq hL hE hC₀ hte hU a ha hRate
  let G := UpperGradientMaterialMeans.gradientCoefficient K Cp Cg Cgeometry CI CB C₀
  let s₀ := te/tau q L k
  let g := fun s => |G| *(1+s₀+s)^6*UpperGradientMaterialMeans.errorSize q L E s k
  let f := receiverError q L E K Cp Cg Cgeometry CI CB C₀ te k
  let c := 24576*(C₀+4)/D q L k
  have hD := D_pos hL q k
  have hr : timeRatio q L k ≤ 1 := by
    dsimp only [timeRatio]
    exact (div_le_one (tau_pos q L k)).mpr
      (HierarchyNeutralTailClock.tau_le hq hL.le (Nat.le_succ k))
  have hs₀ : 0 ≤ s₀ := div_nonneg hte (tau_pos q L k).le
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hGC := hG (s₀:=s₀) (C:=G) k hq hL hE hs₀ hU a ha hRate
  have hm := hMoment hU a ha hRate
  have hf : Continuous f := by
    change Continuous (fun s => receiverError q L E K Cp Cg Cgeometry CI CB C₀ te k s)
    dsimp only [receiverError,UpperGradientMaterialMeans.errorSize]
    fun_prop
  have hFI := hf.continuousOn.integrableOn_compact (μ:=(volume : Measure ℝ)) (isCompact_Icc (a:=(0:ℝ)) (b:=U))
  have hwf := (hm.1.mul hf.continuousOn).integrableOn_compact (μ:=(volume : Measure ℝ)) isCompact_Icc
  have hMajor (s : ℝ) (hs : s ∈ Icc (0:ℝ) U) :
      weight a s*f s ≤ weight a s*g s+c*(weight a s*(1+s)^1) := by
    have hPos := error_nonneg (q:=q) k hL hE hs.1
    have hg : G*(1+s₀+s)^6*UpperGradientMaterialMeans.errorSize q L E s k ≤ g s := by
      dsimp only [g]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self G) (by positivity)) hPos
    have hp : C₀*timeRatio q L k+4*s ≤ (C₀+4)*(1+s) := by
      have hh := mul_le_mul_of_nonneg_left hr hC₀
      nlinarith only [hh,mul_nonneg hC₀ hs.1]
    have hLine := mul_le_mul_of_nonneg_left hp (show 0 ≤ 12288*(2/D q L k) by positivity)
    have he : f s ≤ g s+c*(1+s)^1 := by
      dsimp only [f,receiverError]
      change G*(1+s₀+s)^6*UpperGradientMaterialMeans.errorSize q L E s k+_ ≤ _
      exact (add_le_add hg hLine).trans_eq (by dsimp only [c]; ring)
    exact (mul_le_mul_of_nonneg_left he (show 0 ≤ weight a s from (Real.exp_pos _).le)).trans_eq (by ring)
  have hInt := intervalIntegral.integral_mono_on hU
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hwf)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hGC.2.2.1).add
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hm.2.1).const_mul c)) hMajor
  rw [intervalIntegral.integral_add
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hGC.2.2.1)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hm.2.1).const_mul c),
    intervalIntegral.integral_const_mul] at hInt
  have hPaid : (∫ s in 0..U, weight a s*f s) ≤
      Wg*|G| *(1+s₀)^6*WeightedUpperGradientEnvelope.cost q L E k+c*Wm :=
    hInt.trans (add_le_add hGC.2.2.2 (mul_le_mul_of_nonneg_left hm.2.2 hc))
  have hτ := tau_pos q L k
  have hh := Real.rpow_nonneg (h_pos L).le (beta q)
  have hLinePay : c*Wm ≤ 24576*Wm*(C₀+4)*(1+s₀)*(tau q L k*h L^beta q+(D q L k)⁻¹) := by
    have hFac : (D q L k)⁻¹ ≤ (1+s₀)*(tau q L k*h L^beta q+(D q L k)⁻¹) := by
      apply (le_add_of_nonneg_left (show 0 ≤ tau q L k*h L^beta q by positivity)).trans
      exact le_mul_of_one_le_left (by positivity) (by linarith only [hs₀])
    calc
      _ = 24576*Wm*(C₀+4)*(D q L k)⁻¹ := by dsimp only [c]; ring
      _ ≤ 24576*Wm*(C₀+4)*((1+s₀)*(tau q L k*h L^beta q+(D q L k)⁻¹)) :=
        mul_le_mul_of_nonneg_left hFac (by positivity)
      _ = _ := by ring
  exact ⟨hf.continuousOn,hFI,hwf,hPaid.trans (add_le_add le_rfl hLinePay)⟩


/-- Literal quiet contribution, including the original real phase distance. -/
def quietLoss (q L te : ℝ) (k : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin 2 → ℝ → ℝ) (s : ℝ) : ℝ :=
  quietBudget q L (time te (tau q L k) s) k*
    ‖actualParameters q L (μ 1) k (Φ 1) (time te (tau q L k) s)-
      actualParameters q L (μ 0) k (Φ 0) (time te (tau q L k) s)‖

/-- The entire actual packet is retained first. Only its explicit error
is paid; the exact quiet budget times the true chart difference remains. -/
theorem exists_constants {lam : ℝ} (hlam : 0 < lam) :
    ∃ Wg > 0, ∃ Wm > 0,
    ∀ {Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te θ S T : ℝ} {N k : ℕ},
      3 ≤ q → 0 < L → 0 ≤ E → 0 ≤ C₀ → 0 ≤ C → 0 ≤ te →
      te+tau q L (k+1)*S ≤ T →
      ∀ (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
        (Φ : Fin (k+1) → Fin 2 → ℝ → ℝ) (u : ℝ → VortexState),
      ClosedParameterData q L T k μ Φ →
      IntegratedData Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te θ S N k μ (Φ (Fin.last k)) u →
      IntegratedData Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te θ S N k μ (Φ (Fin.last k)) u ∧
      ∀ U ≥ 0, U ≤ timeRatio q L k*S → ∀ a : ℝ → ℝ, IntegrableOn a (Icc 0 U) →
      (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 U)), lam/2 ≤ a s) →
      let Q := quietLoss q L te k μ (Φ (Fin.last k))
      let R := nonlinearRemainder q L te N k μ (Φ (Fin.last k)) u θ
      ContinuousOn Q (Icc (0:ℝ) U) ∧ IntegrableOn (fun s => weight a s*Q s) (Icc 0 U) ∧
      WeightedPhysicalGradientTails.Weighted a
        (pathCost q L E K Cp Cg Cgeometry CI CB C₀ te N k μ (Φ (Fin.last k))) U
        (price Wg Wm q L E K Cp Cg Cgeometry CI CB C₀ te k+(∫ s in 0..U, weight a s*Q s)) ∧
      IntegrableOn (fun s => weight a s*(|R s|/epsilon q L k)) (Icc 0 U) ∧
      (∫ s in 0..U, weight a s*(|R s|/epsilon q L k)) ≤
        C*(price Wg Wm q L E K Cp Cg Cgeometry CI CB C₀ te k+(∫ s in 0..U, weight a s*Q s)) := by
  obtain ⟨Wg,hWg,Wm,hWm,hError⟩ := receiver_error hlam
  obtain ⟨_,_,hWeight⟩ := FullAgeQuadraticWeightedCostHelper.bounds hlam
  refine ⟨Wg,hWg,Wm,hWm,?_⟩
  intro Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te θ S T N k hq hL hE hC₀ hC hte hEnd μ Φ u hClosed hActual
  refine ⟨hActual,?_⟩
  intro U hU hUS a ha hRate
  dsimp only
  let Q := quietLoss q L te k μ (Φ (Fin.last k))
  let R := nonlinearRemainder q L te N k μ (Φ (Fin.last k)) u θ
  let B := pathCost q L E K Cp Cg Cgeometry CI CB C₀ te N k μ (Φ (Fin.last k))
  let f := fun s => time te (tau q L k) s
  have hτ := tau_pos q L k
  have hClock : tau q L k*(timeRatio q L k*S)=tau q L (k+1)*S := by
    dsimp only [timeRatio]; field_simp [hτ.ne']
  have ht : MapsTo f (Icc (0:ℝ) U) (Icc 0 T) := by
    intro s hs
    refine ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),?_⟩
    change te+tau q L k*s ≤ T
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hs.2.trans hUS) hτ.le)).trans
      (by rwa [hClock])
  have hf : Continuous f := by dsimp only [f,time]; fun_prop
  have hPC (h : Fin 2) : ContinuousOn
      (fun s => actualParameters q L (μ h) k (Φ (Fin.last k) h) (f s)) (Icc (0:ℝ) U) :=
    ((hClosed (Fin.last k)).1 h).2.comp hf.continuousOn ht
  have hQuiet : Continuous (fun s => quietBudget q L (f s) k) := by
    dsimp only [quietBudget,f,time]; fun_prop
  have hQC : ContinuousOn Q (Icc (0:ℝ) U) :=
    hQuiet.continuousOn.mul ((hPC 1).sub (hPC 0)).norm
  have hw := (hWeight (s0:=0) (r:=0) hU le_rfl le_rfl zero_le_one a ha hRate).1
  have hQI := (hw.mul hQC).integrableOn_compact (μ:=(volume : Measure ℝ)) isCompact_Icc
  have hErr := hError (K:=K) (Cp:=Cp) (Cg:=Cg) (Cgeometry:=Cgeometry) (CI:=CI) (CB:=CB) k hq hL hE hC₀ hte hU a ha hRate
  have hBC : ContinuousOn B (Icc (0:ℝ) U) := hErr.1.add hQC
  have hBI := (hw.mul hBC).integrableOn_compact (μ:=(volume : Measure ℝ)) isCompact_Icc
  have hPaid : (∫ s in 0..U, weight a s*B s) ≤
      price Wg Wm q L E K Cp Cg Cgeometry CI CB C₀ te k+(∫ s in 0..U, weight a s*Q s) := by
    have he : (fun s => weight a s*B s) =
        (fun s => weight a s*receiverError q L E K Cp Cg Cgeometry CI CB C₀ te k s+weight a s*Q s) := by
      funext s; dsimp only [B,pathCost,Q,quietLoss]; ring
    rw [he]
    calc
      _ = (∫ s in 0..U, weight a s*receiverError q L E K Cp Cg Cgeometry CI CB C₀ te k s)+
          (∫ s in 0..U, weight a s*Q s) :=
        intervalIntegral.integral_add
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hErr.2.2.1)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hQI)
      _ ≤ _ := add_le_add hErr.2.2.2 le_rfl
  have hOld := (hActual.2 U hU hUS).2.2 (weight a) (hw.integrableOn_compact isCompact_Icc)
  have hPos (s : ℝ) : |weight a s|=weight a s := abs_of_pos (Real.exp_pos _)
  simp_rw [hPos] at hOld
  exact ⟨hQC,hQI,⟨hBC,hBC.integrableOn_compact isCompact_Icc,hBI,hPaid⟩,
    hOld.2.1,hOld.2.2.trans (mul_le_mul_of_nonneg_left hPaid hC)⟩

/-- The existing finite full-age schedule pays the explicit part at one
all-later scale before every cutoff. The actual quiet loss is not absorbed. -/
theorem eventually_on_schedule {q Wg Wm K Cp Cg Cgeometry CI CB C₀ Csched tol : ℝ}
    (hq : 3 ≤ q) (hWg : 0 ≤ Wg) (hWm : 0 ≤ Wm) (hC₀ : 0 ≤ C₀)
    (hCs : 0 ≤ Csched) (htol : 0 < tol) :
    ∀ᶠ L : ℝ in atTop, ∀ k N : ℕ, ∀ te ≥ 0,
      te ≤ Csched*(∑ j ∈ Finset.Icc (k+1) N, tau q L j*(1+ell q L j)) →
      ∀ ζ ≥ 0, price Wg Wm q L (ζ+(eta q L (k+1))^2) K Cp Cg Cgeometry CI CB C₀ te k ≤
        64*(Wg*|UpperGradientMaterialMeans.gradientCoefficient K Cp Cg Cgeometry CI CB C₀|)*ζ+tol := by
  have hA : 0 ≤ Wg*|UpperGradientMaterialMeans.gradientCoefficient K Cp Cg Cgeometry CI CB C₀| :=
    mul_nonneg hWg (abs_nonneg _)
  have hB : 0 ≤ 24576*Wm*(C₀+4) := by positivity
  exact WeightedUpperGradientSmall.eventually_on_schedule hq hA hB hCs htol


private theorem quiet_bound {q L te U : ℝ} (k : ℕ) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hte : 0 ≤ te) (hAge : te/tau q L k ≤ 1) (hU : 0 ≤ U) (s : ℝ) (hs : s ∈ Icc (0:ℝ) U) :
    0 ≤ quietBudget q L (time te (tau q L k) s) k ∧
    quietBudget q L (time te (tau q L k) s) k ≤
      (32*HierarchyQuietSelectedNeutralUpperC1.impulseConstant+192*HierarchyQuietSelectedNeutralUpperC1.costConstant)*(2+U)^2 := by
  have hL0 := L_pos_of_log_eight_le hL
  have hr : timeRatio q L k ≤ 1 := (div_le_one (tau_pos q L k)).mpr
    (HierarchyNeutralTailClock.tau_le hq hL0.le (Nat.le_succ k))
  have hr0 := (timeRatio_pos q L k).le
  have hp : (positionRatio q L k)^2 ≤ 1 := pow_le_one₀ (positionRatio_pos q L k).le
    ((positionRatio_le_one_eighth hq hL k).trans (by norm_num))
  have hCI : 0 ≤ HierarchyQuietSelectedNeutralUpperC1.impulseConstant := by
    dsimp only [HierarchyQuietSelectedNeutralUpperC1.impulseConstant]; positivity
  have hCB : 0 ≤ HierarchyQuietSelectedNeutralUpperC1.costConstant := by
    norm_num [HierarchyQuietSelectedNeutralUpperC1.costConstant]
  have hClock : time te (tau q L k) s/tau q L k=te/tau q L k+s := by
    dsimp only [time]; field_simp [(tau_pos q L k).ne']
  let age := te/tau q L k+s
  have h0 : 0 ≤ age := add_nonneg (div_nonneg hte (tau_pos q L k).le) hs.1
  have h1 : age ≤ 1+U := add_le_add hAge hs.2
  have hP : 1 ≤ (2+U)^2 := by nlinarith only [hU,sq_nonneg U]
  have hQuad : timeRatio q L k*age+age^2 ≤ (2+U)^2 := by
    have hfirst := mul_le_mul_of_nonneg_right hr h0
    have hsq := (sq_le_sq₀ h0 (by linarith only [hU])).mpr h1
    nlinarith only [hfirst,hsq,h1,hU]
  dsimp only [quietBudget]
  rw [hClock]
  change 0 ≤ 32*HierarchyQuietSelectedNeutralUpperC1.impulseConstant*(positionRatio q L k)^2*(timeRatio q L k*age+age^2)+192*HierarchyQuietSelectedNeutralUpperC1.costConstant*timeRatio q L k ∧
    32*HierarchyQuietSelectedNeutralUpperC1.impulseConstant*(positionRatio q L k)^2*(timeRatio q L k*age+age^2)+192*HierarchyQuietSelectedNeutralUpperC1.costConstant*timeRatio q L k ≤
      (32*HierarchyQuietSelectedNeutralUpperC1.impulseConstant+192*HierarchyQuietSelectedNeutralUpperC1.costConstant)*(2+U)^2
  constructor
  · positivity
  · have hImp := mul_le_mul_of_nonneg_left
      (mul_le_mul hp hQuad (by positivity) zero_le_one) (mul_nonneg (by norm_num : (0:ℝ)≤32) hCI)
    have hCost := mul_le_mul_of_nonneg_left (hr.trans hP) (mul_nonneg (by norm_num : (0:ℝ)≤192) hCB)
    calc
      _ = 32*HierarchyQuietSelectedNeutralUpperC1.impulseConstant*
          ((positionRatio q L k)^2*(timeRatio q L k*age+age^2))+
          192*HierarchyQuietSelectedNeutralUpperC1.costConstant*timeRatio q L k := by ring
      _ ≤ _ := (add_le_add hImp hCost).trans_eq (by ring)

/-- Uniform decay of the precise full-stop polynomial; epsilon is its
original hierarchy value, and eta is paid by the proved variance margin. -/
private theorem mixed_scale_small {q A tol : ℝ} (hq : 3 ≤ q) (htol : 0 < tol) :
    ∀ᶠ L : ℝ in atTop, Real.log 8 ≤ L ∧ ∀ k : ℕ,
      (eta q L k)^2 ≤ epsilon q L k ∧ A*(1+ell q L k)^3*epsilon q L k ≤ tol := by
  have hlim : Tendsto (fun x : ℝ => (A*Real.exp 1)*((x+1)^3*Real.exp (-(x+1)))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def,id_eq] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_id)).const_mul (A*Real.exp 1)
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds htol))
  filter_upwards [eventually_ge_atTop (Real.log 8),
    EarlyReceiverClock.eventually_log_distance hq (max 0 x₀),
    variance_polynomial_uniformly_small hq 0 zero_lt_one] with L hL hLog hVar
  refine ⟨hL,?_⟩
  intro k
  have hL0 := L_pos_of_log_eight_le hL
  have hη : (eta q L k)^2 ≤ epsilon q L k := by
    have hh := hVar k
    simp only [pow_zero,one_mul] at hh
    exact ((div_lt_one (epsilon_pos hL0 q k)).mp hh).le
  have hσ : Real.log (sigma q L k) ≤ 0 := by
    rw [log_sigma]
    have hn : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
    have hρ := rho_pos hq
    nlinarith only [mul_nonneg hρ.le hL0.le,mul_nonneg (mul_nonneg hρ.le hL0.le) hn]
  have hEll : x₀ ≤ ell q L k := by
    rw [ell_eq_log_sigma_log_D hL0]
    have hLog0 := (le_max_left _ _).trans (hLog k)
    have hx := (le_max_right _ _).trans (hLog k)
    have hb := beta_pos hq
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hb.le hσ,hLog0,hx]
  have he : Real.exp (-ell q L k)=epsilon q L k := by
    rw [ell,Real.log_div one_ne_zero (epsilon_pos hL0 q k).ne',Real.log_one,sub_eq_add_neg,zero_add,neg_neg]
    exact Real.exp_log (epsilon_pos hL0 q k)
  refine ⟨hη,(?_ : A*(1+ell q L k)^3*epsilon q L k ≤ tol)⟩
  have hh := (hx₀ (ell q L k) hEll).le
  rw [←he]
  calc
    _ = A*Real.exp 1*((ell q L k+1)^3*Real.exp (-(ell q L k+1))) := by
      rw [show -(ell q L k+1)= -ell q L k-1 by ring,Real.exp_sub]
      field_simp
      ring
    _ ≤ tol := hh


/-- Conditional payment of precisely the mixed (5.24) loss on the full
scheduled upper stop. The weighted comparison is explicitly an input,
not a new claim that the Euler comparison or its stop has been proved. -/
theorem eventually_mixed_small {q Ccmp Cs Csched lam tol : ℝ}
    (hq : 3 ≤ q) (hCmp : 0 ≤ Ccmp) (hCs : 0 ≤ Cs) (hSched : 0 ≤ Csched)
    (hlam : 0 < lam) (htol : 0 < tol) :
    ∀ᶠ L : ℝ in atTop, ∀ k N : ℕ, ∀ te ≥ 0,
      te ≤ Csched*(∑ j ∈ Finset.Icc (k+1) N, tau q L j*(1+ell q L j)) →
      ∀ U ≥ 0, U ≤ Cs*(1+ell q L k) → ∀ T : ℝ, te+tau q L k*U ≤ T →
      ∀ (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
        (Φ : Fin (k+1) → Fin 2 → ℝ → ℝ), ClosedParameterData q L T k μ Φ →
      ∀ a : ℝ → ℝ, IntegrableOn a (Icc 0 U) →
      (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 U)), lam/2 ≤ a s) →
      (∀ s ∈ Icc (0:ℝ) U,
        weight a s*‖actualParameters q L (μ 1) k (Φ (Fin.last k) 1) (time te (tau q L k) s)-
          actualParameters q L (μ 0) k (Φ (Fin.last k) 0) (time te (tau q L k) s)‖ ≤
            Ccmp*(epsilon q L k+(eta q L k)^2)) →
      WeightedPhysicalGradientTails.Weighted a (quietLoss q L te k μ (Φ (Fin.last k))) U tol := by
  let Cquiet := 32*HierarchyQuietSelectedNeutralUpperC1.impulseConstant+192*HierarchyQuietSelectedNeutralUpperC1.costConstant
  have hQuiet : 0 ≤ Cquiet := by dsimp only [Cquiet,HierarchyQuietSelectedNeutralUpperC1.impulseConstant,
    HierarchyQuietSelectedNeutralUpperC1.costConstant]; positivity
  let A := 2*Ccmp*Cs*Cquiet*(2+Cs)^2
  obtain ⟨_,_,hWeight⟩ := FullAgeQuadraticWeightedCostHelper.bounds hlam
  filter_upwards [mixed_scale_small (A:=A) hq htol,
    SourceComparisonShortClock.eventually_finite_schedule hq hSched zero_lt_one] with L hSmall hTime
  intro k N te hte hSchedule U hU hHorizon T hEnd μ Φ hClosed a ha hRate h524
  have hL := hSmall.1
  have hL0 := L_pos_of_log_eight_le hL
  have hAge : te/tau q L k ≤ 1 := (hTime.2.2 k (k+1) N (Nat.lt_succ_self k) te hte hSchedule).le
  let Q := quietLoss q L te k μ (Φ (Fin.last k))
  let f := fun s => time te (tau q L k) s
  let P := 1+ell q L k
  have hP : 1 ≤ P := by dsimp only [P]; linarith only [ell_nonneg hq hL k]
  have hε := epsilon_pos hL0 q k
  have hη := (hSmall.2 k).1
  have hτ := tau_pos q L k
  have hf : Continuous f := by dsimp only [f,time]; fun_prop
  have ht : MapsTo f (Icc (0:ℝ) U) (Icc 0 T) := fun s hs =>
    ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  have hQC : ContinuousOn Q (Icc (0:ℝ) U) :=
    (by dsimp only [quietBudget,f,time]; fun_prop : Continuous (fun s => quietBudget q L (f s) k)).continuousOn.mul
      (((hClosed (Fin.last k)).2.2.2.2).comp hf.continuousOn ht)
  have hw := (hWeight (s0:=0) (r:=0) hU le_rfl le_rfl zero_le_one a ha hRate).1
  have hQI := (hw.mul hQC).integrableOn_compact (μ:=(volume : Measure ℝ)) isCompact_Icc
  let M := Ccmp*(epsilon q L k+(eta q L k)^2)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hMpay : M ≤ 2*Ccmp*epsilon q L k := by
    dsimp only [M]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hη) hCmp).trans_eq (by ring)
  have hMajor (s : ℝ) (hs : s ∈ Icc (0:ℝ) U) : weight a s*Q s ≤ M*Cquiet*(2+U)^2 := by
    have hQB := quiet_bound k hq hL hte hAge hU s hs
    have hDiff : 0 ≤ weight a s*‖actualParameters q L (μ 1) k (Φ (Fin.last k) 1) (f s)-
        actualParameters q L (μ 0) k (Φ (Fin.last k) 0) (f s)‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    calc
      _ = quietBudget q L (f s) k*(weight a s*‖actualParameters q L (μ 1) k (Φ (Fin.last k) 1) (f s)-
          actualParameters q L (μ 0) k (Φ (Fin.last k) 0) (f s)‖) := by dsimp only [Q,quietLoss,f]; ring
      _ ≤ (Cquiet*(2+U)^2)*M := mul_le_mul hQB.2 (h524 s hs) hDiff (mul_nonneg hQuiet (sq_nonneg _))
      _ = _ := by ring
  have hInt := intervalIntegral.integral_mono_on hU
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hQI) intervalIntegrable_const hMajor
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hInt
  have hSquare : (2+U)^2 ≤ (2+Cs)^2*P^2 := by
    rw [←mul_pow]
    apply (sq_le_sq₀ (by linarith only [hU]) (by positivity)).mpr
    have hEll := ell_nonneg hq hL k
    change 2+U ≤ (2+Cs)*(1+ell q L k)
    nlinarith only [hHorizon,hEll]
  have hPay : U*(M*Cquiet*(2+U)^2) ≤ A*P^3*epsilon q L k := by
    calc
      _ = U*M*Cquiet*(2+U)^2 := by ring
      _ ≤ (Cs*P)*M*Cquiet*(2+U)^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHorizon hM) hQuiet) (sq_nonneg _)
      _ ≤ (Cs*P)*(2*Ccmp*epsilon q L k)*Cquiet*(2+U)^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMpay (by positivity)) hQuiet) (sq_nonneg _)
      _ ≤ (Cs*P)*(2*Ccmp*epsilon q L k)*Cquiet*((2+Cs)^2*P^2) :=
        mul_le_mul_of_nonneg_left hSquare (by positivity)
      _ = _ := by dsimp only [A]; ring
  exact ⟨hQC,hQC.integrableOn_compact isCompact_Icc,hQI,
    hInt.trans (hPay.trans (hSmall.2 k).2)⟩


/-- One scale pays the actual physical path cost on every full scheduled
upper stop, conditional on the explicitly identified (5.24) comparison.
All original stopped packets, chart phases and actual histories are retained. -/
theorem uniform_payment {lam : ℝ} (hlam : 0 < lam) :
    ∃ Wg > 0, ∀ {q K Cp Cg Cgeometry CI CB C₀ Ccmp Cs Csched tol : ℝ},
      3 ≤ q → 0 ≤ C₀ → 0 ≤ Ccmp → 0 ≤ Cs → 0 ≤ Csched → 0 < tol →
      ∀ᶠ L : ℝ in atTop, ∀ k N : ℕ, ∀ te ≥ 0,
      te ≤ Csched*(∑ j ∈ Finset.Icc (k+1) N, tau q L j*(1+ell q L j)) →
      ∀ ζ ≥ 0, ∀ Cproj C θ S T : ℝ, 0 ≤ C → te+tau q L (k+1)*S ≤ T →
      ∀ (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
        (Φ : Fin (k+1) → Fin 2 → ℝ → ℝ) (u : ℝ → VortexState),
      ClosedParameterData q L T k μ Φ →
      IntegratedData Cproj C q L (ζ+(eta q L (k+1))^2) K Cp Cg Cgeometry CI CB C₀ te θ S N k μ (Φ (Fin.last k)) u →
      IntegratedData Cproj C q L (ζ+(eta q L (k+1))^2) K Cp Cg Cgeometry CI CB C₀ te θ S N k μ (Φ (Fin.last k)) u ∧
      ∀ U ≥ 0, U ≤ timeRatio q L k*S → U ≤ Cs*(1+ell q L k) →
      ∀ a : ℝ → ℝ, IntegrableOn a (Icc 0 U) →
      (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 U)), lam/2 ≤ a s) →
      (∀ s ∈ Icc (0:ℝ) U,
        weight a s*‖actualParameters q L (μ 1) k (Φ (Fin.last k) 1) (time te (tau q L k) s)-
          actualParameters q L (μ 0) k (Φ (Fin.last k) 0) (time te (tau q L k) s)‖ ≤
            Ccmp*(epsilon q L k+(eta q L k)^2)) →
      let budget := 64*(Wg*|UpperGradientMaterialMeans.gradientCoefficient K Cp Cg Cgeometry CI CB C₀|)*ζ+tol
      WeightedPhysicalGradientTails.Weighted a
        (pathCost q L (ζ+(eta q L (k+1))^2) K Cp Cg Cgeometry CI CB C₀ te N k μ (Φ (Fin.last k))) U budget ∧
      IntegrableOn (fun s => weight a s*(|nonlinearRemainder q L te N k μ (Φ (Fin.last k)) u θ s|/epsilon q L k)) (Icc 0 U) ∧
      (∫ s in 0..U, weight a s*(|nonlinearRemainder q L te N k μ (Φ (Fin.last k)) u θ s|/epsilon q L k)) ≤ C*budget := by
  obtain ⟨Wg,hWg,Wm,hWm,hPay⟩ := exists_constants hlam
  refine ⟨Wg,hWg,?_⟩
  intro q K Cp Cg Cgeometry CI CB C₀ Ccmp Cs Csched tol hq hC₀ hCmp hCs hSched htol
  filter_upwards [eventually_ge_atTop (Real.log 8),
    eventually_on_schedule (K:=K) (Cp:=Cp) (Cg:=Cg) (Cgeometry:=Cgeometry) (CI:=CI) (CB:=CB)
      hq hWg.le hWm.le hC₀ hSched (half_pos htol),
    eventually_mixed_small hq hCmp hCs hSched hlam (half_pos htol)] with L hL hPrice hMix
  intro k N te hte hSchedule ζ hζ Cproj C θ S T hC hEnd μ Φ u hClosed hActual
  refine ⟨hActual,?_⟩
  intro U hU hUS hHorizon a ha hRate h524
  dsimp only
  have hBound := ((hPay hq (L_pos_of_log_eight_le hL) (add_nonneg hζ (sq_nonneg _))
    hC₀ hC hte hEnd μ Φ u hClosed hActual).2 U hU hUS a ha hRate)
  have hEndU : te+tau q L k*U ≤ T := by
    have hClock : tau q L k*(timeRatio q L k*S)=tau q L (k+1)*S := by
      dsimp only [timeRatio]; field_simp [(tau_pos q L k).ne']
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hUS (tau_pos q L k).le)).trans (by rwa [hClock])
  have hQ := hMix k N te hte hSchedule U hU hHorizon T hEndU μ Φ hClosed a ha hRate h524
  have hTotal := add_le_add (hPrice k N te hte hSchedule ζ hζ) hQ.2.2.2
  have hBudget : price Wg Wm q L (ζ+(eta q L (k+1))^2) K Cp Cg Cgeometry CI CB C₀ te k+
      (∫ s in 0..U, weight a s*quietLoss q L te k μ (Φ (Fin.last k)) s) ≤
      64*(Wg*|UpperGradientMaterialMeans.gradientCoefficient K Cp Cg Cgeometry CI CB C₀|)*ζ+tol := by
    linarith only [hTotal]
  exact ⟨⟨hBound.2.2.1.1,hBound.2.2.1.2.1,hBound.2.2.1.2.2.1,
      hBound.2.2.1.2.2.2.trans hBudget⟩,
    hBound.2.2.2.1,hBound.2.2.2.2.trans (mul_le_mul_of_nonneg_left hBudget hC)⟩

end EulerLean.Patch.ActualReceiverPathCostWeighted
