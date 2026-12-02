import EulerLean.Patch.MaterialReceiverComparisonBound

/-! Integrate a measured four-term bound on the existing receiver interval.
All constants and the tolerance are chosen before the hierarchy scale. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapComparisonIntegralBound
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open SourceNormalizationJetsC1 CurrentWeightedDifferenceIntegral
open private weighted_point from EulerLean.Patch.MaterialReceiverComparisonBound

theorem eventually_small {q K Ccmp Cevt Cs tol : ℝ} (hq : 3≤q) (hK : 1≤K)
    (hcmp : 0≤Ccmp) (hevt : 0≤Cevt) (hCs : 0≤Cs) (htol : 0<tol) :
    ∀ᶠ L:ℝ in atTop,∀ (k:ℕ) (te S EU:ℝ) (rate R E X:ℝ→ℝ),
    let τ:=tau q L k
    let w:=ReferenceBox.width q L k
    let α:=positionRatio q L k
    let ε:=epsilon q L k
    let η:=eta q L k
    0≤te → te/τ≤1 → 0≤S → S≤Cs*(1+ell q L k) → 0≤EU →
    IntegrableOn rate (Icc 0 S) → (∀s∈Icc (0:ℝ) S,0≤rate s) → IntegrableOn R (Icc 0 S) →
    (∀s∈Ioo (0:ℝ) S, let age:=time te τ s/τ
      0≤X s ∧ X s≤1 ∧ weight rate s*E s≤Ccmp*(ε+η^2)*(1+EU) ∧ weight rate s*X s≤Ccmp*(ε+η^2)*(1+EU) ∧
      |R s|≤K*(w*(1+age)*E s+α^2*(Cevt*α^2*age*X s+(X s)^2)+η^2)) →
    IntegrableOn (fun s=>weight rate s*|R s|) (Icc 0 S) ∧
    ∀U∈Icc (0:ℝ) S,(∫s in 0..U,weight rate s*|R s|)/ε≤tol*(1+EU) := by
  let D := K*(2*Ccmp*(1+Cevt)+1)*(2+Cs)^2
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hD : 0 < D := by dsimp only [D]; positivity
  filter_upwards [eventually_ge_atTop (Real.log 8),ReceiverComparisonMargins.comparison hq (div_pos htol hD) 2,
      variance_polynomial_uniformly_small hq 0 zero_lt_one] with L hL hPay hVar
  intro k te S EU rate R E X
  dsimp only
  intro hte hAge₀ hS hSched hEU ha ha₀ hR hData
  let τ := tau q L k
  let w := ReferenceBox.width q L k
  let α := positionRatio q L k
  let ε := epsilon q L k
  let η := eta q L k
  let t := time te τ
  let V := w+α^2+η^2/ε
  let T := (2+Cs)*(1+ell q L k)
  have hτ : 0 < τ := tau_pos q L k
  have hε : 0 < ε := epsilon_pos (L_pos_of_log_eight_le hL) q k
  have hη : η^2 ≤ ε := by
    have hh := (hVar k).le
    simpa only [pow_zero,one_mul,div_le_iff₀ hε,one_mul,η,ε] using hh
  have hEll := ell_nonneg hq hL k
  have hST : 2+S ≤ T := by dsimp only [T]; nlinarith only [hSched,hEll]
  have hT : 1 ≤ T := by linarith only [hS,hST]
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hEU₁ : 1 ≤ 1+EU := le_add_of_nonneg_right hEU
  have hw : 0 ≤ w := add_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hα₁ : α^2 ≤ 1 := pow_le_one₀ (positionRatio_pos q L k).le ((positionRatio_le_one_eighth hq hL k).trans (by norm_num))
  have hV : 0 ≤ V := add_nonneg (add_nonneg hw (sq_nonneg _)) (div_nonneg (sq_nonneg _) hε.le)
  have hWC : ContinuousOn (weight rate) (Icc (0:ℝ) S) := (((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr ha).absolutelyContinuousOnInterval_intervalIntegral
    (by simp)).continuousOn.mono Icc_subset_uIcc |>.neg.rexp
  have hAbs : IntegrableOn (fun s => |R s|) (Icc 0 S) := hR.abs
  have hWI : IntegrableOn (fun s => weight rate s*|R s|) (Icc 0 S) := hAbs.continuousOn_mul hWC isCompact_Icc
  let F := K*(2*Ccmp*(1+Cevt)+1)*T*V*(1+EU)*ε
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hPoint (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) : weight rate s*|R s| ≤ F := by
    obtain ⟨hx₀,hx,hE,hX,hRB⟩ := hData s hs
    have hTime : t s/τ=te/τ+s := by dsimp only [t,time]; field_simp
    have ht : 0 ≤ t s := add_nonneg hte (mul_nonneg hτ.le hs.1.le)
    have hAge : 1+t s/τ ≤ T := by rw [hTime]; linarith only [hAge₀,hs.2.le,hST]
    have hm₀ : 0 ≤ weight rate s := (Real.exp_pos _).le
    have hm : weight rate s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (intervalIntegral.integral_nonneg hs.1.le (fun v hv => ha₀ v ⟨hv.1,hv.2.trans hs.2.le⟩)))
    have hMajor := weighted_point hK₀ hevt hw (sq_nonneg α) hα₁ (div_nonneg ht hτ.le) hAge
      hx₀ hx (sq_nonneg η) hm₀ hm hE hX hRB
    have hH : Ccmp*(ε+η^2)*(1+EU) ≤ 2*Ccmp*ε*(1+EU) := by
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη hcmp) (zero_le_one.trans hEU₁)]
    have hbase : w+α^2 ≤ V := le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hε.le)
    have hvr : η^2/ε ≤ V := le_add_of_nonneg_left (add_nonneg hw (sq_nonneg _))
    have hvarT : η^2 ≤ T*V*(1+EU)*ε := by
      rw [←div_le_iff₀ hε]
      exact hvr.trans ((le_mul_of_one_le_left hV hT).trans (le_mul_of_one_le_right (mul_nonneg hT₀ hV) hEU₁))
    apply hMajor.trans
    calc
      _ ≤ K*((V*(1+Cevt)*T)*(2*Ccmp*ε*(1+EU))+T*V*(1+EU)*ε) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbase (by positivity)) hT₀) hH
          (by positivity) (by positivity)) hvarT) hK₀
      _ = F := by dsimp only [F]; ring
  refine ⟨hWI,?_⟩
  intro U hU
  have hsub : Icc (0:ℝ) U ⊆ Icc 0 S := Icc_subset_Icc le_rfl hU.2
  have hAE : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Icc 0 U)), weight rate s*|R s| ≤ F := by
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioo).mono (fun s hs => hPoint s ⟨hs.1,hs.2.trans_le hU.2⟩)
  have hInt := intervalIntegral.integral_mono_ae_restrict hU.1 ((intervalIntegrable_iff_integrableOn_Icc_of_le hU.1).mpr (hWI.mono_set hsub))
    (intervalIntegrable_const (c:=F)) hAE
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hInt
  have hP := (le_div_iff₀ hD).mp (hPay k)
  apply (div_le_iff₀ hε).mpr
  calc
    _ ≤ U*F := hInt
    _ ≤ T*F := mul_le_mul_of_nonneg_right (by linarith only [hU.2,hST]) hF
    _ = ((1+ell q L k)^2*V*D)*(1+EU)*ε := by dsimp only [F,T,D]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (zero_le_one.trans hEU₁)) hε.le

end EulerLean.Patch.BootstrapComparisonIntegralBound
