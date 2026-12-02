import EulerLean.Patch.ReceiverWeightReplacement
import EulerLean.Scales.EarlyReceiverClock
import EulerLean.Scales.SourceComparisonShortClock
import EulerLean.Vortex.SourceSaddleRateDifference

/-! Printed pp. 57–59. The provisional upper bound on the normalized
expanding coordinate controls the early effective rate. Both the
absolute derivative estimates and the inherited physical age are retained. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.StoppedReceiverEffectiveRate
open Set Filter MeasureTheory Vortex SourceSaddleRateDifference CurrentWeightedDifferenceIntegral
open scoped Topology

/-- Uniform bounds on the actual effective rate and its deviation from
the source saddle eigenvalue, retaining the separate quiet U. -/
theorem on_box : ∃ C ≥ 1, ∃ M > 0, ∀ p ∈ smallSaddleBox, ∀ q ∈ smallSaddleBox,
    effectiveRate p q ≤ M ∧ (C*|q.2.1| ≤ 1/16 → lambda/2 ≤ effectiveRate p q) ∧
    |effectiveRate p q-lambda| ≤ C*(|p.1-1|+|p.2.1-q.2.1|+|p.2.2|+2*|q.2.1|) := by
  obtain ⟨C,hC,hCols⟩ := SourceSaddleRateDifference.exists_bound
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  let ref : Shape := (1,0,0)
  have hRef : ref ∈ smallSaddleBox := by norm_num [ref,smallSaddleBox]
  have hUnitRate : coordinateRate ref=lambda := by simpa [ref,lambda] using coordinateRate_reference 1 zero_lt_one
  refine ⟨C,hC,lambda+4*C,by linarith only [lambda_pos,hC],?_⟩
  intro p hp q hq
  obtain ⟨_,_,heff,hLow⟩ := hCols p hp q hq
  obtain ⟨_,hBC,_,_⟩ := hCols p hp ref hRef
  let A := coefficientA p ref
  let U := coefficientU p ref
  let V := coefficientV p ref
  have hA : |A| ≤ C := by linarith only [hBC,abs_nonneg U,abs_nonneg V]
  have hU : |U| ≤ C := by linarith only [hBC,abs_nonneg A,abs_nonneg V]
  have hV : |V| ≤ C := by linarith only [hBC,abs_nonneg A,abs_nonneg U]
  have hd : coordinateRate p-lambda = A*(p.1-1)+U*p.2.1+V*p.2.2 := by
    simpa only [←hUnitRate,ref,sub_zero] using (column_difference hp hRef)
  have hz := abs_add_le (A*(p.1-1)+U*p.2.1) (V*p.2.2)
  have hz' := abs_add_le (A*(p.1-1)) (U*p.2.1)
  simp only [abs_mul] at hz hz'
  have hSum : |coordinateRate p-lambda| ≤ C*(|p.1-1|+|p.2.1|+|p.2.2|) := by
    rw [hd]
    linarith only [hz,hz',mul_le_mul_of_nonneg_right hA (abs_nonneg (p.1-1)),
      mul_le_mul_of_nonneg_right hU (abs_nonneg p.2.1),mul_le_mul_of_nonneg_right hV (abs_nonneg p.2.2)]
  have hSimple : |effectiveRate p q-lambda| ≤ C*(|q.2.1|+|p.1-1|+|p.2.1|+|p.2.2|) :=
    (abs_sub_le _ (coordinateRate p) _).trans ((add_le_add heff hSum).trans_eq (by ring))
  have hBox (z : Shape) (hz : z ∈ smallSaddleBox) : |z.1-1| ≤ 1 ∧ |z.2.1| ≤ 1 ∧ |z.2.2| ≤ 1 := by
    refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
      linarith only [hz.1.1,hz.1.2,hz.2.1.1,hz.2.1.2,hz.2.2.1,hz.2.2.2]
  refine ⟨?_,hLow,?_⟩
  · have hh := mul_le_mul_of_nonneg_left (show |q.2.1|+|p.1-1|+|p.2.1|+|p.2.2| ≤ 4 by
      linarith only [(hBox q hq).2.1,(hBox p hp).1,(hBox p hp).2.1,(hBox p hp).2.2]) hC0
    linarith only [(abs_le.mp hSimple).2,hh]
  · have hu' := abs_sub_le p.2.1 q.2.1 0
    simp only [sub_zero] at hu'
    exact hSimple.trans (mul_le_mul_of_nonneg_left (by linarith only [hu']) hC0)

/-- The genuine rate history is integrable and bounded below. The sign
of the coordinate difference is unrestricted on the provisional stop. -/
theorem early {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hBox : ∀ p ∈ smallSaddleBox, ∀ q ∈ smallSaddleBox,
      effectiveRate p q ≤ M ∧ (C*|q.2.1| ≤ 1/16 → lambda/2 ≤ effectiveRate p q) ∧
      |effectiveRate p q-lambda| ≤ C*(|p.1-1|+|p.2.1-q.2.1|+|p.2.2|+2*|q.2.1|))
    {S b s₀ w ε A B U : ℝ} (hS : 0 ≤ S) (hb : 0 ≤ b) (hs₀ : s₀ ∈ Icc (0:ℝ) 1)
    (hw : 0 ≤ w) (hε : 0 ≤ ε) (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (p q : ℝ → Shape) (hp : ContinuousOn p (Icc (0:ℝ) S)) (hq : ContinuousOn q (Icc (0:ℝ) S))
    (hpBox : MapsTo p (Icc (0:ℝ) S) smallSaddleBox) (hqBox : MapsTo q (Icc (0:ℝ) S) smallSaddleBox)
    (hQuiet : ∀ s ∈ Icc (0:ℝ) S, |(q s).2.1| ≤ B*w) (hQuietSmall : C*(B*w) ≤ 1/16)
    (hAbs : ∀ s ∈ Icc (0:ℝ) (min b S), |(p s).1-1| ≤ A*w*(s₀+s) ∧ |(p s).2.2| ≤ A*w)
    (hBoot : ∀ s ∈ Icc (0:ℝ) (min b S),
      weight (fun t => effectiveRate (p t) (q t)) s*|(p s).2.1-(q s).2.1| ≤ U*ε) :
    let a := fun t => effectiveRate (p t) (q t)
    ContinuousOn a (Icc (0:ℝ) S) ∧ IntegrableOn a (Icc 0 S) ∧
    (∀ s ∈ Icc (0:ℝ) S, lambda/2 ≤ a s ∧ a s ≤ M) ∧
    ∀ s ∈ Icc (0:ℝ) (min b S),
      |∫ t in 0..s, a t-lambda| ≤ C*(2*A+2*B+U)*(1+b)^2*Real.exp (M*b)*(ε+w) := by
  let a := fun t => effectiveRate (p t) (q t)
  have hPair : ContinuousOn (fun t => (p t,q t)) (Icc (0:ℝ) S) := hp.prodMk hq
  have hMap : MapsTo (fun t => (p t,q t)) (Icc (0:ℝ) S) (smallSaddleBox ×ˢ smallSaddleBox) :=
    fun t ht => ⟨hpBox ht,hqBox ht⟩
  have hc' : ContinuousOn ((Function.uncurry effectiveRate) ∘ (fun t => (p t,q t))) (Icc (0:ℝ) S) :=
    continuousOn_effectiveRate.comp hPair hMap
  have hc : ContinuousOn a (Icc (0:ℝ) S) := hc'

  have hrates (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) := hBox (p s) (hpBox hs) (q s) (hqBox hs)
  have hL (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : lambda/2 ≤ a s := (hrates s hs).2.1
    ((mul_le_mul_of_nonneg_left (hQuiet s hs) hC).trans hQuietSmall)
  refine ⟨hc,hc.integrableOn_compact isCompact_Icc,fun s hs => ⟨hL s hs,(hrates s hs).1⟩,?_⟩
  let cost := (1+b)*Real.exp (M*b)*(ε+w)
  have hb1 : 1 ≤ 1+b := by linarith only [hb]
  have he1 := Real.one_le_exp (mul_nonneg hM.le hb)
  have hCost (x : ℝ) (hx : 0 ≤ x) (hxe : x ≤ ε+w) : x ≤ cost := by
    dsimp only [cost]
    exact hxe.trans (le_mul_of_one_le_left (add_nonneg hε hw) (one_le_mul_of_one_le_of_one_le hb1 he1))
  have hWA : (1+b)*w ≤ cost := by
    dsimp only [cost]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left hε).trans (le_mul_of_one_le_left (add_nonneg hε hw) he1)) (by positivity)
  have hEcost : ε*Real.exp (M*b) ≤ cost := by
    have hh := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hw : ε ≤ ε+w) (Real.exp_pos (M*b)).le
    rw [mul_comm ε]
    exact hh.trans ((le_mul_of_one_le_left (by positivity : 0 ≤ Real.exp (M*b)*(ε+w)) hb1).trans_eq (by dsimp only [cost]; ring))
  let F := C*(2*A+2*B+U)*cost
  have hF : 0 ≤ F := by dsimp only [F,cost]; positivity
  have hSub : Icc (0:ℝ) (min b S) ⊆ Icc 0 S := Icc_subset_Icc le_rfl (min_le_right _ _)
  have hPt (t : ℝ) (ht : t ∈ Icc (0:ℝ) (min b S)) : |a t-lambda| ≤ F := by
    have htS := hSub ht
    have htb : t ≤ b := ht.2.trans (min_le_left _ _)
    have hAI := hc.intervalIntegrable_of_Icc (μ:=volume) hS
    have hIt := hAI.mono_set (show uIcc (0:ℝ) t ⊆ uIcc 0 S by
      rw [uIcc_of_le ht.1,uIcc_of_le hS]; exact Icc_subset_Icc le_rfl htS.2)
    have hi := intervalIntegral.integral_mono_on ht.1 hIt (intervalIntegrable_const (b:=t) (c:=M))
      (fun z hz => (hrates z ⟨hz.1,hz.2.trans htS.2⟩).1)
    simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hi
    have hGrow : |(p t).2.1-(q t).2.1| ≤ U*ε*Real.exp (M*b) := by
      have he : Real.exp (∫ z in 0..t, a z) ≤ Real.exp (M*b) :=
        Real.exp_le_exp.mpr (hi.trans ((mul_comm t M).trans_le (mul_le_mul_of_nonneg_left htb hM.le)))
      have h := mul_le_mul_of_nonneg_right (hBoot t ht) (Real.exp_pos (∫ z in 0..t, a z)).le
      change Real.exp (-(∫ z in 0..t, a z))*|(p t).2.1-(q t).2.1| * Real.exp (∫ z in 0..t, a z) ≤ U*ε*Real.exp (∫ z in 0..t, a z) at h
      rw [Real.exp_neg] at h
      calc
        _ = (Real.exp (∫ z in 0..t, a z))⁻¹*|(p t).2.1-(q t).2.1| *Real.exp (∫ z in 0..t, a z) := by field_simp
        _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left he (mul_nonneg hU hε))
    have hAV : |(p t).1-1|+|(p t).2.2| ≤ (2*A)*cost := by
      have htA := (hAbs t ht).1
      have htV := (hAbs t ht).2
      have hsum : s₀+t+1 ≤ 2*(1+b) := by linarith only [hs₀.2,htb,hb]
      have h1 := mul_le_mul_of_nonneg_left hsum (mul_nonneg hA hw)
      have h2 := mul_le_mul_of_nonneg_left hWA (show 0 ≤ 2*A by positivity)
      linarith only [htA,htV,h1,h2]
    have hQ := (hQuiet t htS).trans (mul_le_mul_of_nonneg_left (hCost w hw (le_add_of_nonneg_left hε)) hB)
    have hUB := hGrow.trans ((mul_assoc U ε _).trans_le (mul_le_mul_of_nonneg_left hEcost hU))
    exact (hrates t htS).2.2.trans (mul_le_mul_of_nonneg_left (by
      linarith only [hAV,hQ,hUB] : |(p t).1-1|+|(p t).2.1-(q t).2.1|+|(p t).2.2|+2*|(q t).2.1| ≤ (2*A+2*B+U)*cost) hC) |>.trans_eq (by dsimp only [F]; ring)
  intro s hs
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=s) (f:=fun t => a t-lambda) (C:=F)
    (fun t ht => by
      rw [uIoc_of_le hs.1] at ht
      exact hPt t ⟨ht.1.le,ht.2.trans hs.2⟩)
  simp only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hs.1] at hInt
  have hsb : s ≤ 1+b := by linarith only [hs.2.trans (min_le_left _ _)]
  exact hInt.trans ((mul_le_mul_of_nonneg_left hsb hF).trans_eq (by dsimp only [F,cost]; ring))

open Scales ReceiverCoefficient ReceiverShootingPhaseInterval SignedCoefficient

/-- On every scheduled receiver, the original provisional upper bound
and the absolute chart estimates pay the early rate primitive. A single
L before every receiver then gives the signed integral with its true
effective rate on every prefix past the source entrance. -/
theorem signed_on_hierarchy :
    ∃ sEnt > 0, ∃ M > 0, ∃ c > 0, M*c < 1/4 ∧ c < 4/M ∧
    ∀ {q K a₀ C₀ : ℝ} (u : ℝ → VortexState), 3 ≤ q → a₀ < 0 → 16 ≤ K → 0 < C₀ →
    TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u →
    ∀ A B U Csched : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ U → 0 ≤ Csched →
    ∀ᶠ L : ℝ in atTop, ∀ n N : ℕ, ∀ te S ψ : ℝ, 0 ≤ te → sEnt ≤ S → ψ ∈ Icc psiMinus psiPlus →
      te ≤ Csched*(∑ j ∈ Finset.Icc (n+1) N, tau q L j*(1+ell q L j)) →
      let b := c*Real.log (D q L n)
      let s₀ := te/tau q L n
      let w := ReferenceBox.width q L n
      let ε := epsilon q L n
      ∀ pₜ pᵩ : ℝ → Shape, ContinuousOn pₜ (Icc (0:ℝ) S) → ContinuousOn pᵩ (Icc (0:ℝ) S) →
      MapsTo pₜ (Icc (0:ℝ) S) smallSaddleBox → MapsTo pᵩ (Icc (0:ℝ) S) smallSaddleBox →
      (∀ s ∈ Icc (0:ℝ) S, |(pᵩ s).2.1| ≤ B*w) →
      (∀ s ∈ Icc (0:ℝ) (min b S), |(pₜ s).1-1| ≤ A*w*(s₀+s) ∧ |(pₜ s).2.2| ≤ A*w) →
      let a := fun t => effectiveRate (pₜ t) (pᵩ t)
      (∀ s ∈ Icc (0:ℝ) (min b S), weight a s*|(pₜ s).2.1-(pᵩ s).2.1| ≤ U*ε) →
      let f := actualForcing u (timeRatio q L n) ψ
      let value := ∫ t in 0..S, weight a t*f t
      ContinuousOn a (Icc (0:ℝ) S) ∧ IntegrableOn a (Icc 0 S) ∧
      (∀ s ∈ Icc (0:ℝ) S, lambda/2 ≤ a s ∧ a s ≤ M) ∧
      IntervalIntegrable (fun t => weight a t*f t) volume 0 S ∧
      (∫ t in 0..S, |(weight a t-Real.exp (-lambda*t))*f t|) ≤ mStar/16 ∧
      |value-H ψ| ≤ mStar/8 ∧ 7*mStar/8 ≤ value ∧ value ≤ 1+mStar/8 := by
  obtain ⟨sEnt,hEnt,hModel⟩ := ReceiverWeightReplacement.signed_model
  obtain ⟨C,hC,M,hM,hBox⟩ := on_box
  let c := 1/(8*M)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hMc : M*c=(1:ℝ)/8 := by dsimp only [c]; field_simp
  have hc4 : c < 4/M := (lt_div_iff₀ hM).mpr (by linarith only [hMc])
  refine ⟨sEnt,hEnt,M,hM,c,hc,by linarith only [hMc],hc4,?_⟩
  intro q K a₀ C₀ u hq ha hK hC₀ hSource A B U Csched hA hB hU hCs
  obtain ⟨r₀,hr₀,η,hη,b₀,hb₀,hForcing⟩ := hModel u ha hK hC₀ hSource
  have hC0 := zero_le_one.trans hC
  let P := C*(2*A+2*B+U)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hRatio : Tendsto (fun L : ℝ => Real.exp (-(alpha q)*L)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero,one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (alpha q) (alpha_pos hq)
  filter_upwards [EarlyReceiverClock.eventually_pay hq hc (by linarith only [hMc] : M*c ≤ 1/4) hP hη 2 b₀,
    ReferenceBox.eventually_all_small hq (mul_nonneg hC0 hB) (by norm_num : (0:ℝ)<1/16),
    SourceComparisonShortClock.eventually_finite_schedule hq hCs zero_lt_one,hRatio.eventually (gt_mem_nhds hr₀)]
    with L hPay hQuietPrice hTime hRatioL
  intro n N te S ψ hte hS hψ hSchedule
  dsimp only
  intro pₜ pᵩ hp hq' hpBox hqBox hQuiet hAbs hBoot
  let b := c*Real.log (D q L n)
  let w := ReferenceBox.width q L n
  let ε := epsilon q L n
  have hL0 := L_pos_of_log_eight_le hTime.1
  have hε := epsilon_pos hL0 q n
  have hw : 0 ≤ w := add_nonneg (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hS0 := hEnt.le.trans hS
  have hs₀ : te/tau q L n ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hte (tau_pos q L n).le,(hTime.2.2 n (n+1) N (Nat.lt_succ_self n) te hte hSchedule).le⟩
  have hQprice : C*(B*w) ≤ 1/16 := (mul_assoc C B w).symm.trans_le (hQuietPrice.2 n).le
  have hb₁ : b₀ ≤ b := (hPay n).1
  obtain ⟨hCont,hInt,hBounds,hPrim⟩ := early hC0 hM hBox hS0 (hb₀.le.trans hb₁) hs₀
    hw hε.le hA hB hU pₜ pᵩ hp hq' hpBox hqBox hQuiet hQprice hAbs hBoot
  have hr : timeRatio q L n ≤ r₀ := by
    apply le_trans _ (le_of_lt hRatioL)
    rw [timeRatio_eq_radialRatio_rpow,radialRatio_eq_exp,←Real.exp_mul]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (mul_nonneg hL0.le (alpha_pos hq).le) (Nat.cast_nonneg (α:=ℝ) n)])
  have hPrice : P*(1+b)^2*Real.exp (M*b)*(ε+w) ≤ η := by
    have hD := (D_pos hL0 q n).le
    apply le_trans _ ((hPay n).2.1.trans (hPay n).2.2)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (inv_nonneg.mpr hD)) (by positivity)
  have hRate := (ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioo (a:=(0:ℝ)) (b:=S))).mono
    (fun s hs => (hBounds s (Ioo_subset_Icc_self hs)).1)
  exact ⟨hCont,hInt,hBounds,hForcing (timeRatio_pos q L n) hr hb₁ hS hψ _ hInt hRate (fun s hs => (hPrim s hs).trans hPrice)⟩

end EulerLean.Patch.StoppedReceiverEffectiveRate
