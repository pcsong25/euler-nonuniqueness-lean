import EulerLean.Patch.OriginalWeightComparison
import EulerLean.Scales.ReceiverCutoffPrice

/-! The cost of replacing the effective weight in the signed moment integral
on p. 58. Both the logarithmic early interval and the full late tail are
bounded by a fixed inverse power of the actual adjacent distance. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverWeightPrice
open Set Filter MeasureTheory Vortex Scales SourceSaddleRateDifference CurrentWeightedDifferenceIntegral
open ReceiverCoefficient SignedCoefficient StoppedReceiverEffectiveRate
open scoped Topology

theorem eventually_price {q K a₀ C₀ Ash B U : ℝ} (u : ℝ → VortexState)
    (hq : 3 ≤ q) (ha₀ : a₀ < 0) (hC₀ : 0 < C₀)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u)
    (hAsh : 0 ≤ Ash) (hB : 0 ≤ B) (hU : 0 ≤ U) :
    ∃d>(0:ℝ),d≤1 ∧ ∃J≥(0:ℝ),∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ∀ te S ψ : ℝ, 0 ≤ te → 0 ≤ S →
      te/tau q L n ≤ 1 →
      let w := ReferenceBox.width q L n
      let ε := epsilon q L n
      let f := actualForcing u (timeRatio q L n) ψ
      ∀ pₜ pᵩ : ℝ → Shape, ContinuousOn pₜ (Icc (0:ℝ) S) → ContinuousOn pᵩ (Icc (0:ℝ) S) →
        MapsTo pₜ (Icc (0:ℝ) S) smallSaddleBox → MapsTo pᵩ (Icc (0:ℝ) S) smallSaddleBox →
        (∀ s ∈ Icc (0:ℝ) S, |(pᵩ s).2.1| ≤ B*w) →
        (∀ s ∈ Icc (0:ℝ) S, |(pₜ s).1-1| ≤ Ash*w*(te/tau q L n+s) ∧ |(pₜ s).2.2| ≤ Ash*w) →
        let a := fun s=>effectiveRate (pₜ s) (pᵩ s)
        (∀ s ∈ Icc (0:ℝ) S,weight a s*|(pₜ s).2.1-(pᵩ s).2.1| ≤ U*ε) →
        IntegrableOn (fun s=>(weight a s-Real.exp (-lambda*s))*f s) (Icc 0 S) ∧
        (∫s in 0..S,|(weight a s-Real.exp (-lambda*s))*f s|)≤J*(D q L n)^(-d) := by
  obtain ⟨C,hC,M,hM,hBox⟩ := on_box
  let c := 1/(8*M)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hMc : M*c=(1:ℝ)/8 := by dsimp only [c]; field_simp
  let l := lambda/2
  have hl : 0 < l := half_pos lambda_pos
  let W := 2*C₀*(1/l+1/l^2)
  have hW : 0 < W := by dsimp only [W]; positivity
  let P := C*(2*Ash+2*B+U)
  have hC₁ := zero_le_one.trans hC
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  obtain ⟨d,hd,hd1,loss⟩:=ReceiverCutoffPrice.both hq hc lambda_pos
  refine ⟨d,hd,hd1,W*(4*P+1),by positivity,?_⟩
  filter_upwards [loss,EarlyReceiverClock.eventually_pay hq hc (by linarith only [hMc] : M*c ≤ 1/4) hP zero_lt_one 2 0,
    ReferenceBox.eventually_all_small hq (mul_nonneg hC₁ hB) (by norm_num : (0:ℝ)<1/16),
    eventually_ge_atTop (Real.log 8)] with L losses hPay hWidth hL8
  intro n te S ψ hte hS hAge
  dsimp only
  intro pₜ pᵩ hp hq' hpBox hqBox hQuiet hShape hBoot
  let b := c*Real.log (D q L n)
  let w := ReferenceBox.width q L n
  let r := timeRatio q L n
  let a := fun t=>effectiveRate (pₜ t) (pᵩ t)
  let f := actualForcing u r ψ
  have hL := L_pos_of_log_eight_le hL8
  have hr : 0 < r := timeRatio_pos _ _ _
  have hr₁ : r ≤ 1 := (div_le_one (tau_pos q L n)).mpr (HierarchyNeutralTailClock.tau_le hq hL.le (Nat.le_succ n))
  have hε := epsilon_pos hL q n
  have hw : 0 ≤ w := add_nonneg (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hb : 0 ≤ b := (hPay n).1
  have hs₀ : te/tau q L n ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hte (tau_pos q L n).le,hAge⟩
  obtain ⟨hCts,hInt,hRate,hPrim⟩ := early hC₁ hM hBox hS hb hs₀ hw hε.le hAsh hB hU
    pₜ pᵩ hp hq' hpBox hqBox hQuiet ((mul_assoc C B w).symm.trans_le (hWidth.2 n).le)
    (fun s hs=>hShape s ⟨hs.1,hs.2.trans (min_le_right _ _)⟩) (fun s hs=>hBoot s ⟨hs.1,hs.2.trans (min_le_right _ _)⟩)
  let X:=Real.log (D q L n)
  let E:=4*P*(1+b)^2*Real.exp (-X/4)
  have hE:0≤E:=by dsimp only [E];positivity
  have hPrice:P*(1+b)^2*Real.exp (M*b)*(epsilon q L n+w)≤E:=by
    apply le_trans _ (hPay n).2.1
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (inv_nonneg.mpr (D_pos hL q n).le)) (by positivity)
  have hLow := (ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioo (a:=(0:ℝ)) (b:=S))).mono
    (fun s hs=>(hRate s (Ioo_subset_Icc_self hs)).1)
  have hf : ContinuousOn f (Icc (0:ℝ) S) :=
    (continuousOn_actualForcing ha₀ hr (fun t ht=>(hSource.1 t ht).2) ψ).mono Icc_subset_Ici_self
  have hGrowth (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : |f s| ≤ C₀*(1+s) := by
    have h := ((hSource.2.2.2.2.2.2.2.1 r r hr hr ψ).2.2.2.2.2 s hs.1).2.2.2.2.1
    rw [show r^2/r=r by field_simp] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hr₁]) hC₀.le)
  obtain ⟨hi,hDiff⟩:=ReceiverWeightReplacement.compare lambda_pos hb hS hE (hPay n).2.2 hC₀.le a f hInt hLow hf hGrowth
    (fun s hs=>(hPrim s hs).trans hPrice)
  have hEpow:E≤4*P*(D q L n)^(-d):=by
    simpa only [E,b,X,mul_assoc] using
      mul_le_mul_of_nonneg_left (losses n).1 (show 0≤4*P by positivity)
  have htail:Real.exp (-l*b)*(1+b)≤(D q L n)^(-d):=by
    simpa only [l,b,neg_mul,mul_assoc] using (losses n).2
  refine ⟨hi,hDiff.trans ?_⟩
  change W*(E+Real.exp (-l*b)*(1+b))≤W*(4*P+1)*(D q L n)^(-d)
  simpa only [add_mul,one_mul,mul_assoc] using mul_le_mul_of_nonneg_left (add_le_add hEpow htail) hW.le

end EulerLean.Patch.ReceiverWeightPrice
