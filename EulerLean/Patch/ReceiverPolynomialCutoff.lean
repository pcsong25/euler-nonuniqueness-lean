import EulerLean.Patch.WeightedUpperGradientEnvelope
import EulerLean.Scales.EarlyReceiverClock

/-! The half-rate late tail in the actual projection comparison on
printed page 58, with its full exponential and polynomial at cutoff. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverPolynomialCutoff
open Set Filter MeasureTheory Scales CurrentWeightedDifferenceIntegral
open scoped Topology

/-- The late tail of every fixed polynomial retains the entire half-rate
exponential. The same moment constant works at every endpoint. -/
theorem tail {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    ∃ W > 0, ∀ {S b : ℝ}, 0 ≤ b → b ≤ S → ∀ a : ℝ → ℝ,
    IntegrableOn a (Icc 0 S) → (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), lam/2 ≤ a s) →
    (∫ s in b..S, weight a s*(1+s)^m) ≤ W*Real.exp (-(lam/2)*b)*(1+b)^m := by
  obtain ⟨W,hW,hMoment⟩ := WeightedUpperGradientEnvelope.moment hlam m
  obtain ⟨_,_,hWeight⟩ := FullAgeQuadraticWeightedCostHelper.bounds hlam
  refine ⟨W,hW,?_⟩
  intro S b hb hbS a ha hRate
  let l := lam/2
  let f := fun s : ℝ => weight a s*(1+s)^m
  let k := fun s : ℝ => Real.exp (-l*s)*(1+s)^m
  let P := Real.exp (-l*b)*(1+b)^m
  have hS := hb.trans hbS
  have hD : 0 ≤ S-b := sub_nonneg.mpr hbS
  have hP : 0 ≤ P := mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith only [hb]) _)
  have ⟨hw,hPt,_,_⟩ := hWeight (s0:=0) (r:=0) hS le_rfl le_rfl zero_le_one a ha hRate
  have hK : Continuous k := by dsimp only [k]; fun_prop
  have hFI : IntervalIntegrable (fun x => f (x+b)) volume 0 (S-b) := by
    have hF : ContinuousOn f (Icc (0:ℝ) S) := hw.mul ((continuous_const.add continuous_id).pow m).continuousOn
    apply (hF.comp (continuous_id.add_const b).continuousOn ?_).intervalIntegrable_of_Icc hD
    intro s hs
    change s+b ∈ Icc (0:ℝ) S
    exact ⟨add_nonneg hs.1 hb,by linarith only [hs.2]⟩
  have hBound (s : ℝ) (hs : s ∈ Icc (0:ℝ) (S-b)) : f (s+b) ≤ P*k s := by
    have hsb : s+b ∈ Icc (0:ℝ) S := ⟨add_nonneg hs.1 hb,by linarith only [hs.2]⟩
    have hPoly := pow_le_pow_left₀ (show 0 ≤ 1+(s+b) by linarith only [hsb.1])
      (show 1+(s+b) ≤ (1+b)*(1+s) by nlinarith only [mul_nonneg hb hs.1]) m
    rw [mul_pow] at hPoly
    calc
      f (s+b) ≤ Real.exp (-l*(s+b))*((1+b)^m*(1+s)^m) :=
        mul_le_mul (hPt _ hsb) hPoly (pow_nonneg (by linarith only [hsb.1]) _) (Real.exp_pos _).le
      _ = P*k s := by dsimp only [P,k]; rw [mul_add,Real.exp_add]; ring
  have hCompare := intervalIntegral.integral_mono_on hD hFI ((hK.intervalIntegrable _ _).const_mul P) hBound
  rw [intervalIntegral.integral_comp_add_right,zero_add,sub_add_cancel,intervalIntegral.integral_const_mul] at hCompare
  have hConst : IntegrableOn (fun _ : ℝ => l) (Icc 0 (S-b)) := continuousOn_const.integrableOn_compact isCompact_Icc
  have hLow : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 (S-b))), lam/2 ≤ (fun _ : ℝ => l) t :=
    Eventually.of_forall fun _ => le_rfl
  have hKbd := (hMoment hD _ hConst hLow).2.2
  have he (t : ℝ) : weight (fun _ => l) t=Real.exp (-l*t) := by
    simp only [weight,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    congr 1; ring
  simp_rw [he] at hKbd
  exact hCompare.trans ((mul_le_mul_of_nonneg_left hKbd hP).trans_eq (by dsimp only [P,l]; ring))

/-- The early bound is on the actual normalized defect before the cutoff.
Afterwards a global polynomial envelope suffices. Endpoints before the
cutoff are included. -/
theorem split {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    ∃ W > 0, ∀ {S b E G : ℝ}, 0 ≤ S → 0 ≤ b → 0 ≤ E → 0 ≤ G → ∀ a g : ℝ → ℝ,
    IntegrableOn a (Icc 0 S) → (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), lam/2 ≤ a s) →
    ContinuousOn g (Icc (0:ℝ) S) → (∀ s ∈ Icc (0:ℝ) (min b S), g s ≤ E*(1+s)^m) →
    (∀ s ∈ Icc (0:ℝ) S, g s ≤ G*(1+s)^m) →
    WeightedPhysicalGradientTails.Weighted a g S (W*(E+G*Real.exp (-(lam/2)*b)*(1+b)^m)) := by
  obtain ⟨W₁,hW₁,hMoment⟩ := WeightedUpperGradientEnvelope.moment hlam m
  obtain ⟨W₂,hW₂,hTail⟩ := tail hlam m
  refine ⟨max W₁ W₂,hW₁.trans_le (le_max_left _ _),?_⟩
  intro S b E G hS hb hE hG a g ha hRate hg hEarly hGlobal
  obtain ⟨hw,hwi,hTotal⟩ := hMoment hS a ha hRate
  let f := fun s : ℝ => weight a s*g s
  let k := fun s : ℝ => weight a s*(1+s)^m
  have hf : ContinuousOn f (Icc (0:ℝ) S) := hw.mul hg
  have hk : ContinuousOn k (Icc (0:ℝ) S) := hw.mul ((continuous_const.add continuous_id).pow m).continuousOn
  have hk0 (s : ℝ) (hs : 0 ≤ s) : 0 ≤ k s := mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith only [hs]) _)
  have hComp {x y B : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ S)
      (hBound : ∀ s ∈ Icc x y, g s ≤ B*(1+s)^m) : (∫ s in x..y, f s) ≤ B*(∫ s in x..y, k s) := by
    have hSub := Icc_subset_Icc hx hy
    have hInt := intervalIntegral.integral_mono_on (μ:=volume) hxy ((hf.mono hSub).intervalIntegrable_of_Icc hxy)
      (((hk.mono hSub).intervalIntegrable_of_Icc hxy).const_mul B)
      (fun s hs => (mul_le_mul_of_nonneg_left (hBound s hs) (show 0 ≤ weight a s from (Real.exp_pos _).le)).trans_eq (by
        dsimp only [k]; ring))
    rwa [intervalIntegral.integral_const_mul] at hInt
  let x := min b S
  have hx : 0 ≤ x := le_min hb hS
  have hxS : x ≤ S := min_le_right _ _
  have hNonneg : 0 ≤ ∫ s in x..S, k s := intervalIntegral.integral_nonneg hxS
    (fun s hs => hk0 s (hx.trans hs.1))
  have hSum := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((hk.mono (Icc_subset_Icc le_rfl hxS)).intervalIntegrable_of_Icc hx)
    ((hk.mono (Icc_subset_Icc hx le_rfl)).intervalIntegrable_of_Icc hxS)
  have hHead : (∫ s in 0..x, k s) ≤ W₁ := by linarith only [hSum,hNonneg,hTotal]
  have hEarlyI := (hComp le_rfl hx hxS hEarly).trans (mul_le_mul_of_nonneg_left hHead hE)
  let P := Real.exp (-(lam/2)*b)*(1+b)^m
  have hP : 0 ≤ P := mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith only [hb]) _)
  have hLate : (∫ s in x..S, f s) ≤ G*(W₂*P) := by
    rcases le_total b S with h | h
    · change (∫ s in min b S..S, f s) ≤ _
      rw [min_eq_left h]
      have hT := hTail hb h a ha hRate
      exact (hComp hb h le_rfl (fun s hs => hGlobal s ⟨hb.trans hs.1,hs.2⟩)).trans
        (mul_le_mul_of_nonneg_left (hT.trans_eq (by dsimp only [P]; ring)) hG)
    · simp only [x,min_eq_right h,intervalIntegral.integral_same]
      exact mul_nonneg hG (mul_nonneg hW₂.le hP)
  have hfSum := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((hf.mono (Icc_subset_Icc le_rfl hxS)).intervalIntegrable_of_Icc hx)
    ((hf.mono (Icc_subset_Icc hx le_rfl)).intervalIntegrable_of_Icc hxS)
  refine ⟨hg,hg.integrableOn_compact isCompact_Icc,hf.integrableOn_compact isCompact_Icc,?_⟩
  change (∫ s in 0..S, f s) ≤ max W₁ W₂*(E+G*Real.exp (-(lam/2)*b)*(1+b)^m)
  rw [←hfSum]
  have h1 := mul_le_mul_of_nonneg_left (le_max_left W₁ W₂) hE
  have h2 := mul_le_mul_of_nonneg_right (le_max_right W₁ W₂) (mul_nonneg hG hP)
  have hTot := add_le_add hEarlyI hLate
  change (∫ s in 0..x, f s)+(∫ s in x..S, f s) ≤ E*W₁+G*(W₂*P) at hTot
  apply hTot.trans
  calc
    _ ≤ max W₁ W₂*(E+G*P) := by nlinarith only [h1,h2]
    _ = _ := by dsimp only [P]; ring

/-- On the logarithmic cutoff the two separate normalized errors have
exponents 1/4 and λc/2. A single scale makes their sum smaller than the
prescribed tolerance for every index and every stopped endpoint. -/
theorem on_hierarchy {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    ∃ W > 0, ∀ {q M c A G tol : ℝ}, 3 ≤ q → 0 < c → M*c ≤ 1/4 → 0 ≤ A → 0 ≤ G → 0 < tol →
    ∀ j : ℕ, ∀ᶠ L : ℝ in atTop, ∀ k : ℕ, let X := Real.log (D q L k)
      let b := c*X
      let base := epsilon q L k+ReferenceBox.width q L k+(D q L k)⁻¹
      let early := 4*(W*A)*(1+b)^j*Real.exp (-X/4)
      let late := W*G*Real.exp (-(lam/2*c)*X)*(1+b)^m
      ∀ S ≥ 0, ∀ a g : ℝ → ℝ, IntegrableOn a (Icc 0 S) →
      (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), lam/2 ≤ a s) → ContinuousOn g (Icc (0:ℝ) S) →
      (∀ s ∈ Icc (0:ℝ) (min b S), g s ≤ (A*(1+b)^j*Real.exp (M*b)*base)*(1+s)^m) →
      (∀ s ∈ Icc (0:ℝ) S, g s ≤ G*(1+s)^m) →
      WeightedPhysicalGradientTails.Weighted a g S (early+late) ∧ early+late ≤ tol := by
  obtain ⟨W,hW,hSplit⟩ := split hlam m
  refine ⟨W,hW,?_⟩
  intro q M c A G tol hq hc hMc hA hG ht j
  let l := lam/2
  have hl : 0 < l := half_pos hlam
  have hTail : Tendsto (fun y : ℝ => (W*G*Real.exp l)*(y^m*Real.exp (-l*y))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m:ℝ) l hl).const_mul (W*G*Real.exp l)
  obtain ⟨y₀,hy₀⟩ := eventually_atTop.mp (hTail.eventually (gt_mem_nhds (half_pos ht)))
  filter_upwards [EarlyReceiverClock.eventually_pay hq hc hMc (mul_nonneg hW.le hA) (half_pos ht) j (max 0 y₀),
    eventually_gt_atTop (0:ℝ)] with L hPay hL
  intro k
  dsimp only
  intro S hS a g ha hRate hg hearly hglobal
  let X := Real.log (D q L k)
  let b := c*X
  let base := epsilon q L k+ReferenceBox.width q L k+(D q L k)⁻¹
  let E := A*(1+b)^j*Real.exp (M*b)*base
  have hb : 0 ≤ b := (le_max_left _ _).trans (hPay k).1
  have hy : y₀ ≤ 1+b := by linarith only [(le_max_right _ _).trans (hPay k).1]
  have hBase : 0 ≤ base := by
    dsimp only [base,ReferenceBox.width]
    positivity [epsilon_pos hL q k,tau_pos q L k,h_pos L,D_pos hL q k]
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  obtain ⟨hg',hgi,hwi,hbd⟩ := hSplit hS hb hE hG a g ha hRate hg hearly hglobal
  have hEarly : W*E ≤ 4*(W*A)*(1+b)^j*Real.exp (-X/4) :=
    (show W*E=(W*A)*(1+b)^j*Real.exp (M*b)*base by dsimp only [E]; ring).trans_le (hPay k).2.1
  have hLateArg : -(lam/2*c)*X = -l*b := by dsimp only [l,b]; ring
  have hLate : W*G*Real.exp (-(lam/2*c)*X)*(1+b)^m ≤ tol/2 := by
    rw [hLateArg]
    apply le_trans _ (hy₀ (1+b) hy).le
    rw [show -l*b=l+ -l*(1+b) by ring,Real.exp_add]
    apply le_of_eq; ring
  refine ⟨⟨hg',hgi,hwi,hbd.trans ?_⟩,?_⟩
  · rw [hLateArg]
    change W*(E+G*Real.exp (-l*b)*(1+b)^m) ≤ 4*(W*A)*(1+b)^j*Real.exp (-X/4)+W*G*Real.exp (-l*b)*(1+b)^m
    linarith only [hEarly]
  · linarith only [(hPay k).2.2,hLate]

end EulerLean.Patch.ReceiverPolynomialCutoff
