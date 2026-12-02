import EulerLean.Patch.MaterialReceiverGrowth
import EulerLean.Scales.HierarchyNeutralTailClock

/-! Uniform comparison with the source exponential on every stopped
endpoint, including endpoints before the auxiliary forcing entrance. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalWeightComparison
open Set Filter MeasureTheory Vortex Scales SourceSaddleRateDifference CurrentWeightedDifferenceIntegral
open ReceiverCoefficient SignedCoefficient StoppedReceiverEffectiveRate
open scoped Topology

/-- The weight replacement may be paid to any fixed accuracy before
the scale and the cutoff are chosen. The angle and stopped endpoint
are arbitrary. The bounds on the two chart shapes are on the original
event clock, including the physical age at entry. -/
theorem eventually_compare {q K a₀ C₀ Ash B U Csched tol : ℝ} (u : ℝ → VortexState)
    (hq : 3 ≤ q) (ha₀ : a₀ < 0) (hC₀ : 0 < C₀)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u)
    (hAsh : 0 ≤ Ash) (hB : 0 ≤ B) (hU : 0 ≤ U) (hCs : 0 ≤ Csched) (htol : 0 < tol) :
    ∀ᶠ L : ℝ in atTop, ∀ n N : ℕ, ∀ te S ψ : ℝ, 0 ≤ te → 0 ≤ S →
      te ≤ Csched*(∑ j ∈ Finset.Icc (n+1) N,tau q L j*(1+ell q L j)) →
      let w := ReferenceBox.width q L n
      let ε := epsilon q L n
      let f := actualForcing u (timeRatio q L n) ψ
      ∀ pₜ pᵩ : ℝ → Shape, ContinuousOn pₜ (Icc (0:ℝ) S) → ContinuousOn pᵩ (Icc (0:ℝ) S) →
        MapsTo pₜ (Icc (0:ℝ) S) smallSaddleBox → MapsTo pᵩ (Icc (0:ℝ) S) smallSaddleBox →
        (∀ s ∈ Icc (0:ℝ) S, |(pᵩ s).2.1| ≤ B*w) →
        (∀ s ∈ Icc (0:ℝ) S, |(pₜ s).1-1| ≤ Ash*w*(te/tau q L n+s) ∧ |(pₜ s).2.2| ≤ Ash*w) →
        let a := fun s=>effectiveRate (pₜ s) (pᵩ s)
        (∀ s ∈ Icc (0:ℝ) S,weight a s*|(pₜ s).2.1-(pᵩ s).2.1| ≤ U*ε) →
        |(∫ s in 0..S,weight a s*f s)-(∫ s in 0..S,Real.exp (-lambda*s)*f s)| ≤ tol := by
  obtain ⟨C,hC,M,hM,hBox⟩ := on_box
  let c := 1/(8*M)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hMc : M*c=(1:ℝ)/8 := by dsimp only [c]; field_simp
  let l := lambda/2
  have hl : 0 < l := half_pos lambda_pos
  let W := 2*C₀*(1/l+1/l^2)
  have hW : 0 < W := by dsimp only [W]; positivity
  let e := min 1 (tol/(2*W))
  have he : 0 < e := lt_min zero_lt_one (div_pos htol (by positivity))
  have hDecay : Tendsto (fun b : ℝ => Real.exp (-l*b)*(1+b)) atTop (𝓝 0) := by
    have h₀ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 l hl
    have h₁ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 l hl
    simp only [Real.rpow_zero,Real.rpow_one,one_mul] at h₀ h₁
    simpa only [zero_add] using (h₀.add h₁).congr (fun b=>by ring)
  obtain ⟨b₀,hTail⟩ := eventually_atTop.mp (hDecay.eventually (gt_mem_nhds he))
  let P := C*(2*Ash+2*B+U)
  have hC₁ := zero_le_one.trans hC
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  filter_upwards [EarlyReceiverClock.eventually_pay hq hc (by linarith only [hMc] : M*c ≤ 1/4) hP he 2 (max 0 b₀),
    ReferenceBox.eventually_all_small hq (mul_nonneg hC₁ hB) (by norm_num : (0:ℝ)<1/16),
    SourceComparisonShortClock.eventually_finite_schedule hq hCs zero_lt_one] with L hPay hWidth hTimes
  intro n N te S ψ hte hS hSch
  dsimp only
  intro pₜ pᵩ hp hq' hpBox hqBox hQuiet hShape hBoot
  let b := c*Real.log (D q L n)
  let w := ReferenceBox.width q L n
  let r := timeRatio q L n
  let a := fun t=>effectiveRate (pₜ t) (pᵩ t)
  let f := actualForcing u r ψ
  have hL := L_pos_of_log_eight_le hTimes.1
  have hr : 0 < r := timeRatio_pos _ _ _
  have hr₁ : r ≤ 1 := (div_le_one (tau_pos q L n)).mpr (HierarchyNeutralTailClock.tau_le hq hL.le (Nat.le_succ n))
  have hε := epsilon_pos hL q n
  have hw : 0 ≤ w := add_nonneg (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hb : 0 ≤ b := (le_max_left _ _).trans (hPay n).1
  have hs₀ : te/tau q L n ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hte (tau_pos q L n).le,(hTimes.2.2 n (n+1) N (Nat.lt_succ_self n) te hte hSch).le⟩
  obtain ⟨hCts,hInt,hRate,hPrim⟩ := early hC₁ hM hBox hS hb hs₀ hw hε.le hAsh hB hU
    pₜ pᵩ hp hq' hpBox hqBox hQuiet ((mul_assoc C B w).symm.trans_le (hWidth.2 n).le)
    (fun s hs=>hShape s ⟨hs.1,hs.2.trans (min_le_right _ _)⟩) (fun s hs=>hBoot s ⟨hs.1,hs.2.trans (min_le_right _ _)⟩)
  have hPrice : P*(1+b)^2*Real.exp (M*b)*(epsilon q L n+w) ≤ e := by
    apply le_trans _ ((hPay n).2.1.trans (hPay n).2.2)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (inv_nonneg.mpr (D_pos hL q n).le)) (by positivity)
  have hLow := (ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioo (a:=(0:ℝ)) (b:=S))).mono
    (fun s hs=>(hRate s (Ioo_subset_Icc_self hs)).1)
  have hf : ContinuousOn f (Icc (0:ℝ) S) :=
    (continuousOn_actualForcing ha₀ hr (fun t ht=>(hSource.1 t ht).2) ψ).mono Icc_subset_Ici_self
  have hGrowth (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : |f s| ≤ C₀*(1+s) := by
    have h := ((hSource.2.2.2.2.2.2.2.1 r r hr hr ψ).2.2.2.2.2 s hs.1).2.2.2.2.1
    rw [show r^2/r=r by field_simp] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hr₁]) hC₀.le)
  obtain ⟨_,hDiff⟩ := ReceiverWeightReplacement.compare lambda_pos hb hS he.le (min_le_left _ _) hC₀.le a f hInt hLow hf hGrowth
    (fun s hs=>(hPrim s hs).trans hPrice)
  have he₂ := (le_div_iff₀ (show 0 < 2*W by positivity)).mp (show e ≤ tol/(2*W) from min_le_right _ _)
  have hPaid : (∫ t in 0..S, |(weight a t-Real.exp (-lambda*t))*f t|) ≤ tol := by
    apply hDiff.trans
    change W*(e+Real.exp (-l*b)*(1+b)) ≤ tol
    linarith only [mul_le_mul_of_nonneg_left (hTail b ((le_max_right _ _).trans (hPay n).1)).le hW.le,he₂]
  have hwC : ContinuousOn (weight a) (Icc (0:ℝ) S) :=
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hInt).absolutelyContinuousOnInterval_intervalIntegral
      (by simp)).continuousOn.mono Icc_subset_uIcc |>.neg.rexp
  have heC : Continuous (fun t : ℝ=>Real.exp (-lambda*t)) := by fun_prop
  have hi : IntervalIntegrable (fun s=>weight a s*f s) volume 0 S := (hwC.mul hf).intervalIntegrable_of_Icc hS
  have hi₀ : IntervalIntegrable (fun s=>Real.exp (-lambda*s)*f s) volume 0 S := (heC.continuousOn.mul hf).intervalIntegrable_of_Icc hS
  change |(∫ s in 0..S,weight a s*f s)-(∫ s in 0..S,Real.exp (-lambda*s)*f s)| ≤ tol
  rw [←intervalIntegral.integral_sub hi hi₀]
  simpa only [←sub_mul] using
    (intervalIntegral.abs_integral_le_integral_abs (f:=fun t=>(weight a t-Real.exp (-lambda*t))*f t) hS).trans hPaid

end EulerLean.Patch.OriginalWeightComparison
