import EulerLean.Patch.ReceiverFineWeightedIntegral

/-! Printed56–57. Actual unweighted action/stable/phase integration before
coupled absorption. The original physical age and inherited values remain. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverFineUnweightedIntegralHelper
open Set Filter MeasureTheory CurrentWeightedDifferenceIntegral
open Euler Vortex FullChartSmooth Scales SourceNormalizationJetsC1
open ReceiverFineWeightedIntegral
open scoped Topology

private theorem neutral_bound {x F : ℝ → ℝ} {S M : ℝ}
    (_hS : 0 ≤ S) (hF : IntegrableOn F (Icc (0:ℝ) S))
    (hEq : ∀ s ∈ Icc (0:ℝ) S,x s=x 0+∫ v in 0..s,F v)
    (hBound : ∀ᵐ v ∂((volume:Measure ℝ).restrict (Ioo 0 S)),|F v| ≤ M) :
    ∀ s ∈ Icc (0:ℝ) S,|x s| ≤ |x 0|+s*M := by
  have hBound' : ∀ᵐ v ∂((volume:Measure ℝ).restrict (Icc 0 S)),|F v| ≤ M := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hBound
  intro s hs
  have hI : IntervalIntegrable F volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (hF.mono_set (Icc_subset_Icc le_rfl hs.2))
  have hh := intervalIntegral.integral_mono_ae_restrict hs.1 hI.abs intervalIntegrable_const
    (hBound'.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl hs.2) le_rfl)))
  have hInt : |∫ v in 0..s,F v| ≤ s*M :=
    (intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=F) hs.1).trans
      (by simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hh)
  rw [hEq s hs]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hInt)

private theorem kernel_bound {l s : ℝ} (hl : 0 < l) :
    (∫ v in 0..s,Real.exp (-l*(s-v))) ≤ 1/l := by
  have hI : IntervalIntegrable (fun v : ℝ=>Real.exp (-l*(s-v))) volume 0 s :=
    (by fun_prop : Continuous (fun v : ℝ=>Real.exp (-l*(s-v)))).intervalIntegrable _ _
  have hD (v : ℝ) : HasDerivAt (fun z : ℝ=>Real.exp (-l*(s-z))/l) (Real.exp (-l*(s-v))) v := by
    have hd : HasDerivAt (fun z : ℝ=>-l*(s-z)) l v := by
      simpa only [neg_mul,mul_neg,mul_one,neg_neg,id_eq] using ((hasDerivAt_id v).const_sub s).const_mul (-l)
    simpa only [mul_div_cancel_right₀ _ hl.ne'] using hd.exp.div_const l
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _=>hD v) hI]
  simp only [sub_self,mul_zero,Real.exp_zero]
  exact sub_le_self _ (div_nonneg (Real.exp_pos _).le hl.le)

/-- Direct use of the true VOC; the inherited stable value is damped too.
This is a local adapter for the already-proved614 output, not new dynamics. -/
private theorem stable_bound {x b F : ℝ → ℝ} {S l M : ℝ}
    (hS : 0 ≤ S) (hl : 0 < l) (hM : 0 ≤ M)
    (hb : IntegrableOn b (Icc (0:ℝ) S)) (hF : IntegrableOn F (Icc (0:ℝ) S))
    (hRate : ∀ᵐ v ∂((volume:Measure ℝ).restrict (Ioo 0 S)),b v ≤ -l)
    (hEq : ∀ s ∈ Icc (0:ℝ) S,weight b s*x s=x 0+∫ v in 0..s,weight b v*F v)
    (hBound : ∀ᵐ v ∂((volume:Measure ℝ).restrict (Ioo 0 S)),|F v| ≤ M) :
    ∀ s ∈ Icc (0:ℝ) S,|x s| ≤ Real.exp (-l*s)*|x 0|+M/l := by
  have hNeg (s : ℝ) : weight (-b) s=(weight b s)⁻¹ := by
    simp only [weight,Pi.neg_apply,intervalIntegral.integral_neg,neg_neg,Real.exp_neg,inv_inv]
  have hRate' : ∀ᵐ v ∂((volume:Measure ℝ).restrict (Ioo 0 S)),(2*l)/2 ≤ (-b) v := by
    filter_upwards [hRate] with v hv
    change (2*l)/2 ≤ -b v
    linarith only [hv]
  have hAI := (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hb
  have hwC : ContinuousOn (weight b) (Icc (0:ℝ) S) :=
    (IntegratedGronwall.absolutelyContinuous_exp
      (hAI.absolutelyContinuousOnInterval_intervalIntegral (c:=0) (by simp)).neg).continuousOn.mono Icc_subset_uIcc
  have hGI : IntegrableOn (fun v=>weight b v*F v) (Icc (0:ℝ) S) :=
    hF.continuousOn_mul hwC isCompact_Icc
  have hBound' : ∀ᵐ v ∂((volume:Measure ℝ).restrict (Icc 0 S)),|F v| ≤ M := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hBound
  intro s hs
  have hw : 0 < weight b s := Real.exp_pos _
  have hRatio (v : ℝ) (hv : v ∈ Icc (0:ℝ) s) :
      weight b v/weight b s ≤ Real.exp (-l*(s-v)) := by
    have h := ReceiverTriangularAbsorption.original_weight_ratio hS hb.neg hRate'
      ⟨hv.1,hv.2.trans hs.2⟩ hs hv.2
    simpa only [hNeg,inv_div_inv,show (2*l)/2=l by ring] using h
  have hInitial : (weight b s)⁻¹ ≤ Real.exp (-l*s) := by
    simpa only [weight,intervalIntegral.integral_same,neg_zero,Real.exp_zero,one_div,sub_zero]
      using hRatio 0 ⟨le_rfl,hs.1⟩
  have hGI' : IntervalIntegrable (fun v=>weight b v*F v) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (hGI.mono_set (Icc_subset_Icc le_rfl hs.2))
  have hK : IntervalIntegrable (fun v=>Real.exp (-l*(s-v))) volume 0 s :=
    (by fun_prop : Continuous (fun v : ℝ=>Real.exp (-l*(s-v)))).intervalIntegrable _ _
  have hPoint : ∀ᵐ v ∂((volume:Measure ℝ).restrict (Icc 0 s)),
      (weight b s)⁻¹*|weight b v*F v| ≤ M*Real.exp (-l*(s-v)) := by
    filter_upwards [hBound'.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl hs.2) le_rfl)),
      ae_restrict_mem measurableSet_Icc] with v hv hm
    have h := mul_le_mul (hRatio v hm) hv (abs_nonneg _) (Real.exp_pos _).le
    simpa only [abs_mul,abs_of_pos (show 0 < weight b v from Real.exp_pos _),div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h
  have hCompare := intervalIntegral.integral_mono_ae_restrict hs.1 (hGI'.abs.const_mul ((weight b s)⁻¹))
    (hK.const_mul M) hPoint
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hCompare
  have hInt : (weight b s)⁻¹*|∫ v in 0..s,weight b v*F v| ≤ M/l := by
    have hh := mul_le_mul_of_nonneg_left
      (intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=fun v=>weight b v*F v) hs.1) (inv_nonneg.mpr hw.le)
    have hk := mul_le_mul_of_nonneg_left (kernel_bound (s:=s) hl) hM
    exact (hh.trans hCompare).trans (by simpa only [div_eq_mul_inv,one_mul] using hk)
  have he : x s=(weight b s)⁻¹*(x 0+∫ v in 0..s,weight b v*F v) := by
    rw [←hEq s hs,inv_mul_cancel_left₀ hw.ne']
  rw [he,abs_mul,abs_of_pos (inv_pos.mpr hw)]
  have hh := mul_le_mul_of_nonneg_left (abs_add_le (x 0) (∫ v in 0..s,weight b v*F v)) (inv_nonneg.mpr hw.le)
  rw [mul_add] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right hInitial (abs_nonneg _)) hInt)


private theorem parameter_norm {D : Parameters} {alpha : ℝ} (ha : 0 < alpha) :
    ‖D‖ ≤ |D.1.1|+|D.1.2.1|+|D.1.2.2|+|D.2.1|+alpha*‖alpha⁻¹ • D.2.2‖ := by
  have hOff : alpha*‖alpha⁻¹ • D.2.2‖=‖D.2.2‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  rw [hOff]
  simp only [Prod.norm_def,Real.norm_eq_abs]
  refine max_le (max_le ?_ (max_le ?_ ?_)) (max_le ?_ ?_)
  all_goals linarith only [abs_nonneg D.1.1,abs_nonneg D.1.2.1,abs_nonneg D.1.2.2,
    abs_nonneg D.2.1,norm_nonneg D.2.2]

private theorem polynomial_neutral {x F : ℝ → ℝ} {S M e s₀ : ℝ} (m : ℕ)
    (_hS : 0 ≤ S) (he : 0 ≤ e) (hs₀ : 0 ≤ s₀)
    (hF : IntegrableOn F (Icc (0:ℝ) S))
    (hEq : ∀ s ∈ Icc (0:ℝ) S,x s=x 0+∫ v in 0..s,F v)
    (hBound : ∀ v ∈ Ioo (0:ℝ) S,|F v| ≤ M+e*(1+s₀+v)^m) :
    ∀ s ∈ Icc (0:ℝ) S,|x s| ≤ |x 0|+s*M+e*s*(1+s₀+s)^m := by
  intro s hs
  have hBD : ∀ᵐ v ∂((volume:Measure ℝ).restrict (Ioo 0 s)),|F v| ≤ M+e*(1+s₀+s)^m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    apply (hBound v ⟨hv.1,hv.2.trans_le hs.2⟩).trans
    have hp : (1+s₀+v)^m ≤ (1+s₀+s)^m :=
      pow_le_pow_left₀ (by linarith only [hs₀,hv.1]) (by linarith only [hv.2]) m
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp he)
  have h := neutral_bound hs.1 (hF.mono_set (Icc_subset_Icc le_rfl hs.2))
    (fun v hv=>hEq v ⟨hv.1,hv.2.trans hs.2⟩) hBD s ⟨hs.1,le_rfl⟩
  exact h.trans_eq (by ring)

private theorem polynomial_stable {x b F : ℝ → ℝ} {S l M e s₀ : ℝ} (m : ℕ)
    (_hS : 0 ≤ S) (hl : 0 < l) (hM : 0 ≤ M) (he : 0 ≤ e) (hs₀ : 0 ≤ s₀)
    (hb : IntegrableOn b (Icc (0:ℝ) S)) (hF : IntegrableOn F (Icc (0:ℝ) S))
    (hRate : ∀ᵐ v ∂((volume:Measure ℝ).restrict (Ioo 0 S)),b v ≤ -l)
    (hEq : ∀ s ∈ Icc (0:ℝ) S,weight b s*x s=x 0+∫ v in 0..s,weight b v*F v)
    (hBound : ∀ v ∈ Ioo (0:ℝ) S,|F v| ≤ M+e*(1+s₀+v)^m) :
    ∀ s ∈ Icc (0:ℝ) S,|x s| ≤ Real.exp (-l*s)*|x 0|+(M+e*(1+s₀+s)^m)/l := by
  intro s hs
  have hBD : ∀ᵐ v ∂((volume:Measure ℝ).restrict (Ioo 0 s)),|F v| ≤ M+e*(1+s₀+s)^m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    apply (hBound v ⟨hv.1,hv.2.trans_le hs.2⟩).trans
    have hp : (1+s₀+v)^m ≤ (1+s₀+s)^m :=
      pow_le_pow_left₀ (by linarith only [hs₀,hv.1]) (by linarith only [hv.2]) m
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp he)
  exact stable_bound hs.1 hl (add_nonneg hM (mul_nonneg he (pow_nonneg (by linarith only [hs₀,hs.1]) m)))
    (hb.mono_set (Icc_subset_Icc le_rfl hs.2)) (hF.mono_set (Icc_subset_Icc le_rfl hs.2))
    (hRate.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hs.2) le_rfl)))
    (fun v hv=>hEq v ⟨hv.1,hv.2.trans hs.2⟩) hBD s ⟨hs.1,le_rfl⟩


open HierarchyQuietSelectedLowerCoordinateC1 SelectedFineTriangularWeightedRemainderHelper
open SelectedFinePhaseComparisonHelper SelectedFineTriangularComparisonHelper
open WeightedWienerSpace

/-- The genuine signed packet is queried at weight ONE without changing
its physical or observed clock and without dividing its variance term. -/
private theorem unweighted_prices_at
    {Cf CqShape Cshape CqPhase CphaseLower Cevt Cy q L κ Λ te H Cv s : ℝ} {n N : ℕ}
    (hCf : 0 ≤ Cf) (hCqS : 0 ≤ CqShape) (hCqP : 0 ≤ CqPhase) (hEvt : 0 ≤ Cevt) (hCv : 0 ≤ Cv)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (hTri : FineTriangularData q L 0 (time te (tau q L n) s) te s n N Ω μ Φ)
    (hJet : FinePhaseJetData q L (time te (tau q L n) s) te s n N Ω μ Φ)
    (hShape : FineWeightedRemainderData Cf CqShape Cshape Cevt Cy q L κ Λ
      (time te (tau q L n) s) n N Ω μ Φ G)
    (hPhase : FinePhaseRemainderData CqPhase CphaseLower Cevt Cy q L κ Λ
      (time te (tau q L n) s) n N Ω μ Φ G)
    (hAge : time te (tau q L n) s/tau q L n ≤ H)
    (hVar : ∀ h : Fin 2,(∑ i : Fin 4,CorrectedEnergyStatic.variance (μ h n i (time te (tau q L n) s))) ≤ 8*Cv*(a q L n)^2)
    (hXi : ‖(positionRatio q L n)⁻¹ • ((actualDifference q L te n μ Φ s).2.2)‖ ≤ 1) :
    ForcePrices Cf CqShape Cshape CqPhase CphaseLower Cevt Cy q L κ Λ te H 1 Cv n N Ω μ Φ G (fun _=>0) s := by
  obtain ⟨_,_,_,_,hA,hV,hP⟩ := ReceiverFineResidualPrice.signed_query
    hCf hCqS hCqP hEvt hCv Ω μ Φ G hTri hJet hShape hPhase (w:=1) ⟨zero_le_one,le_rfl⟩ hAge hVar hXi
  simpa only [ForcePrices,actionForce,stableForce,phaseForce,actualDifference,weight,
    intervalIntegral.integral_zero,neg_zero,Real.exp_zero,one_mul,Prod.fst_sub,Prod.snd_sub] using And.intro hA (And.intro hV hP)


private theorem price_caps {Cq Cl Cp Cv alpha A eta evt Cy H xi Ef El upper Xi F Y : ℝ}
    (hq : 0 ≤ Cq) (hl : 0 ≤ Cl) (hA : 0 ≤ A) (hevt : 0 ≤ evt) (hCy : 0 ≤ Cy)
    (hH : 0 ≤ H) (hxi : xi ≤ Xi) (hf : Ef ≤ F) (hy : El ≤ Y) :
    ReceiverFineResidualPrice.price 1 Cq Cl Cp Cv alpha A eta evt Cy H 1 xi Ef El upper ≤
      feedbackPrice Cq Cl Cp Cv alpha A eta evt Cy H 1 Xi F Y+upper := by
  have h1 := mul_le_mul_of_nonneg_left hxi
    (by positivity : 0 ≤ 2*Cq*alpha^2*(evt*alpha^2*H+1))
  have h2 := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2*Cq*evt*A*H+32*Cl*A)
  have h3 := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 135168*Cl*A*(5+4*Cy))
  simp only [ReceiverFineResidualPrice.price,feedbackPrice,one_mul]
  linarith only [h1,h2,h3]

/-- The actual action, stable and phase rows before triangular absorption.
All caps refer to the actual continuous paths. The only impulse stop used
is xi<=1; phase coupling remains order one and original entry is retained. -/
theorem from_actual_packets : ∃ C : ℝ,1 ≤ C ∧ ∀ (m : ℕ),
    ∀ {Cf CqShape Cshape CqPhase CphaseLower Cevt Cy q L κ Λ te Cv S eS eP : ℝ} {n N : ℕ},
    0 ≤ Cf → 0 ≤ CqShape → 0 ≤ Cshape → 0 ≤ CqPhase → 0 ≤ CphaseLower →
    0 ≤ Cevt → 0 ≤ Cy → 0 ≤ Cv → 0 ≤ S → 0 ≤ te → 0 ≤ eS → 0 ≤ eP →
    ∀ (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
      (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
    IntegralData q L te S n N Ω μ Φ →
    (∀ s ∈ Ioo (0:ℝ) S,
      FineTriangularData q L 0 (time te (tau q L n) s) te s n N Ω μ Φ ∧
      FinePhaseJetData q L (time te (tau q L n) s) te s n N Ω μ Φ ∧
      FineWeightedRemainderData Cf CqShape Cshape Cevt Cy q L κ Λ (time te (tau q L n) s) n N Ω μ Φ G ∧
      FinePhaseRemainderData CqPhase CphaseLower Cevt Cy q L κ Λ (time te (tau q L n) s) n N Ω μ Φ G) →
    (∀ s ∈ Icc (0:ℝ) S,∀ h : Fin 2,
      (actualParameters q L (μ h) n (Φ (Fin.last n) h) (time te (tau q L n) s)).1 ∈ smallSaddleBox) →
    (∀ s ∈ Ioo (0:ℝ) S,C*|(actualParameters q L (μ 0) n (Φ (Fin.last n) 0)
      (time te (tau q L n) s)).1.2.2| ≤ 1/16) →
    (∀ s ∈ Ioo (0:ℝ) S,∀ h : Fin 2,
      (∑ i : Fin 4,CorrectedEnergyStatic.variance (μ h n i (time te (tau q L n) s))) ≤ 8*Cv*(a q L n)^2) →
    (∀ s ∈ Ioo (0:ℝ) S,‖(positionRatio q L n)⁻¹ • (actualDifference q L te n μ Φ s).2.2‖ ≤ 1) →
    ∀ XiStar UStar YStar PStar vQuiet : NNReal,
    (∀ s ∈ Icc (0:ℝ) S,
      let t := time te (tau q L n) s
      let D := actualDifference q L te n μ Φ s
      ‖(positionRatio q L n)⁻¹ • D.2.2‖ ≤ XiStar ∧ |D.1.2.1| ≤ UStar ∧
      |D.1.1|+|D.1.2.2|+coordinateMaximum q L κ Λ μ n Φ G t ≤ YStar ∧
      |D.2.1| ≤ PStar ∧
      |(actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t).1.2.2| ≤ vQuiet) →
    (∀ s ∈ Ioo (0:ℝ) S,
      ‖(ReceiverFineResidualPrice.shapeTerms q L (time te (tau q L n) s) n N Ω μ Φ).2‖ ≤ eS*(1+te/tau q L n+s)^m ∧
      |(ReceiverFineResidualPrice.phaseTerms q L (time te (tau q L n) s) n N Ω μ Φ).2| ≤ eP*(1+te/tau q L n+s)^m) →
    let Fcap := (UStar:ℝ)+YStar+PStar+positionRatio q L n*XiStar
    let H := te/tau q L n+S
    let MS := feedbackPrice CqShape Cshape (8448*(Cf*‖CenteredChart.axesCLM‖)) Cv
      (positionRatio q L n) (tau q L n*h L^beta q) (eta q L n) Cevt Cy H 1 XiStar Fcap YStar
    let MP := feedbackPrice CqPhase CphaseLower (33792*‖CenteredChart.axesCLM‖) Cv
      (positionRatio q L n) (tau q L n*h L^beta q) (eta q L n) Cevt Cy H 1 XiStar Fcap YStar
    let D := actualDifference q L te n μ Φ
    IntegralData q L te S n N Ω μ Φ ∧ ∀ s ∈ Icc (0:ℝ) S,
      |(D s).1.1| ≤ |(D 0).1.1|+s*MS+eS*s*(1+te/tau q L n+s)^m ∧
      |(D s).1.2.2| ≤ Real.exp (-(Vortex.lambda/2)*s)*|(D 0).1.2.2|+
        (MS+(vQuiet:ℝ)*C*((UStar:ℝ)+YStar)+eS*(1+te/tau q L n+s)^m)/(Vortex.lambda/2) ∧
      |(D s).2.1| ≤ |(D 0).2.1|+s*(C*((UStar:ℝ)+YStar)+MP)+eP*s*(1+te/tau q L n+s)^m := by
  obtain ⟨CS,hCS,hSaddle⟩ := SourceStableRateDifference.exists_bound
  obtain ⟨CP,hCP,hPhase⟩ := SourcePhaseRateDifference.exists_bound
  let C := max CS CP
  have hC : 1 ≤ C := hCS.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro m Cf CqShape Cshape CqPhase CphaseLower Cevt Cy q L κ Λ te Cv S eS eP n N
    hCf hCqS hCsh hCqP hCph hEvt hCy hCv hS hte heS heP Ω μ Φ G hInt hPackets hBox hQuiet hVar hXi
    XiStar UStar YStar PStar vQuiet hCaps hUpper
  dsimp only
  let D := actualDifference q L te n μ Φ
  let A := fun s=>(D s).1.1
  let V := fun s=>(D s).1.2.2
  let P := fun s=>(D s).2.1
  let b := stableCoefficient q L te n μ Φ
  let FA := actionForce q L te n N Ω μ Φ
  let FV := stableForce q L te n N Ω μ Φ
  let FP := phaseForce q L te n N Ω μ Φ
  let s₀ := te/tau q L n
  let H := s₀+S
  let Fcap := (UStar:ℝ)+YStar+PStar+positionRatio q L n*XiStar
  let MS := feedbackPrice CqShape Cshape (8448*(Cf*‖CenteredChart.axesCLM‖)) Cv
    (positionRatio q L n) (tau q L n*h L^beta q) (eta q L n) Cevt Cy H 1 XiStar Fcap YStar
  let MP := feedbackPrice CqPhase CphaseLower (33792*‖CenteredChart.axesCLM‖) Cv
    (positionRatio q L n) (tau q L n*h L^beta q) (eta q L n) Cevt Cy H 1 XiStar Fcap YStar
  have hs₀ : 0 ≤ s₀ := div_nonneg hte (tau_pos q L n).le
  have hH : 0 ≤ H := add_nonneg hs₀ hS
  have hAlpha := positionRatio_pos q L n
  have hACoeff : 0 ≤ tau q L n*h L^beta q :=
    mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hMS : 0 ≤ MS := by dsimp only [MS,feedbackPrice];positivity
  have hMP : 0 ≤ MP := by dsimp only [MP,feedbackPrice];positivity
  have hBounds (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) :
      |FA s| ≤ MS+eS*(1+s₀+s)^m ∧
      |FV s| ≤ MS+(vQuiet:ℝ)*C*((UStar:ℝ)+YStar)+eS*(1+s₀+s)^m ∧
      |FP s| ≤ C*((UStar:ℝ)+YStar)+MP+eP*(1+s₀+s)^m := by
    let t := time te (tau q L n) s
    let p := fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
    let E := coordinateMaximum q L κ Λ μ n Φ G t
    have hE : 0 ≤ E := by dsimp only [E,coordinateMaximum];positivity
    obtain ⟨hxc,huc,hyc,hpc,hqc⟩ := hCaps s (Ioo_subset_Icc_self hs)
    have hAV : |(D s).1.1|+|(D s).1.2.2| ≤ YStar := by linarith only [hyc,hE]
    have hEc : E ≤ YStar := by
      linarith only [hyc,abs_nonneg (D s).1.1,abs_nonneg (D s).1.2.2]
    have hFine : ‖D s‖ ≤ Fcap := by
      have hn := parameter_norm (D:=D s) hAlpha
      have hx := mul_le_mul_of_nonneg_left hxc hAlpha.le
      dsimp only [Fcap]
      linarith only [hn,huc,hAV,hpc,hx]
    have hAge : t/tau q L n ≤ H := by
      have he : t/tau q L n=s₀+s := by
        dsimp only [t,time,s₀]
        rw [add_div,mul_div_cancel_left₀ _ (tau_pos q L n).ne']
      rw [he]
      exact add_le_add le_rfl hs.2.le
    obtain ⟨hTri,hJet,hShape,hPhaseR⟩ := hPackets s hs
    have hPrices := unweighted_prices_at hCf hCqS hCqP hEvt hCv Ω μ Φ G
      hTri hJet hShape hPhaseR hAge (hVar s hs) (hXi s hs)
    obtain ⟨hPA,hPV,hPP⟩ := hPrices
    have hPS := price_caps hCqS hCsh hACoeff hEvt hCy hH hxc hFine hEc
      (Cp:=8448*(Cf*‖CenteredChart.axesCLM‖)) (Cv:=Cv) (eta:=eta q L n) (alpha:=positionRatio q L n)
      (upper:=‖(ReceiverFineResidualPrice.shapeTerms q L t n N Ω μ Φ).2‖)
    have hPP' := price_caps hCqP hCph hACoeff hEvt hCy hH hxc hFine hEc
      (Cp:=33792*‖CenteredChart.axesCLM‖) (Cv:=Cv) (eta:=eta q L n) (alpha:=positionRatio q L n)
      (upper:=|(ReceiverFineResidualPrice.phaseTerms q L t n N Ω μ Φ).2|)
    have hSB := (hSaddle (p 1).1 (hBox s (Ioo_subset_Icc_self hs) 1)
      (p 0).1 (hBox s (Ioo_subset_Icc_self hs) 0)).1.2.1
    have hPB := (hPhase (p 1).1 (hBox s (Ioo_subset_Icc_self hs) 1)
      (p 0).1 (hBox s (Ioo_subset_Icc_self hs) 0)).2
    have hbu : |SourceSaddleRateDifference.coefficientU (p 1).1 (p 0).1| ≤ C := by
      linarith only [hSB,abs_nonneg (SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1),
        abs_nonneg (SourceSaddleRateDifference.coefficientV (p 1).1 (p 0).1),show CS ≤ C from le_max_left _ _]
    have hba : |SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1| ≤ C := by
      linarith only [hSB,abs_nonneg (SourceSaddleRateDifference.coefficientU (p 1).1 (p 0).1),
        abs_nonneg (SourceSaddleRateDifference.coefficientV (p 1).1 (p 0).1),show CS ≤ C from le_max_left _ _]
    have hCross : |(p 0).1.2.2| *
        (|SourceSaddleRateDifference.coefficientU (p 1).1 (p 0).1| *|(D s).1.2.1|+
         |SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1| *|(D s).1.1|) ≤
        (vQuiet:ℝ)*C*((UStar:ℝ)+YStar) := by
      have hu := mul_le_mul hbu huc (abs_nonneg _) hC0
      have ha := mul_le_mul_of_nonneg_right hba (abs_nonneg (D s).1.1)
      have hX := mul_le_mul hqc (add_le_add hu ha)
        (add_nonneg (by positivity) (by positivity)) vQuiet.coe_nonneg
      have hy := mul_le_mul_of_nonneg_left hAV (mul_nonneg vQuiet.coe_nonneg hC0)
      nlinarith only [hX,hy,mul_nonneg (mul_nonneg vQuiet.coe_nonneg hC0) (abs_nonneg (D s).1.2.2)]
    have hPhaseCols :
        |SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1| *|(D s).1.1|+
        |SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1| *|(D s).1.2.1|+
        |SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1| *|(D s).1.2.2| ≤ C*((UStar:ℝ)+YStar) := by
      have ha : |SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1| ≤ C := by
        linarith only [hPB,abs_nonneg (SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1),
          abs_nonneg (SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1),show CP ≤ C from le_max_right _ _]
      have hu : |SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1| ≤ C := by
        linarith only [hPB,abs_nonneg (SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1),
          abs_nonneg (SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1),show CP ≤ C from le_max_right _ _]
      have hv : |SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1| ≤ C := by
        linarith only [hPB,abs_nonneg (SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1),
          abs_nonneg (SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1),show CP ≤ C from le_max_right _ _]
      have h1 := mul_le_mul_of_nonneg_right ha (abs_nonneg (D s).1.1)
      have h2 := mul_le_mul hu huc (abs_nonneg _) hC0
      have h3 := mul_le_mul_of_nonneg_right hv (abs_nonneg (D s).1.2.2)
      have h4 := mul_le_mul_of_nonneg_left hAV hC0
      nlinarith only [h1,h2,h3,h4]
    dsimp only [ForcePrices,weight] at hPA hPV hPP
    simp only [intervalIntegral.integral_zero,neg_zero,Real.exp_zero,one_mul] at hPA hPV hPP
    change |FA s| ≤ _ at hPA
    change |FV s| ≤ _ at hPV
    change |FP s| ≤ _ at hPP
    have hUp := hUpper s hs
    refine ⟨?_,?_,?_⟩
    · exact (hPA.trans hPS).trans (add_le_add le_rfl hUp.1)
    · have hv := hPV.trans (add_le_add hCross hPS)
      change |FV s| ≤ (vQuiet:ℝ)*C*((UStar:ℝ)+YStar)+
        (MS+‖(ReceiverFineResidualPrice.shapeTerms q L t n N Ω μ Φ).2‖) at hv
      linarith only [hv,hUp.1]
    · have hp := hPP.trans (add_le_add hPhaseCols hPP')
      change |FP s| ≤ C*((UStar:ℝ)+YStar)+
        (MP+|(ReceiverFineResidualPrice.phaseTerms q L t n N Ω μ Φ).2|) at hp
      linarith only [hp,hUp.2]
  obtain ⟨hAA,hVA,hPA,hBI,hAI,hVI,hPI,hD,hEq⟩ := hInt
  have hStable : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)), b s ≤ -(Vortex.lambda/2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    let p := fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) (time te (tau q L n) s)
    have hGuard : CS*|(p 0).1.2.2| ≤ 1/16 :=
      (mul_le_mul_of_nonneg_right (le_max_left CS CP) (abs_nonneg _)).trans (hQuiet s hs)
    have h := (hSaddle (p 1).1 (hBox s (Ioo_subset_Icc_self hs) 1)
      (p 0).1 (hBox s (Ioo_subset_Icc_self hs) 0)).2.2 hGuard
    change -SourceStableRateDifference.stableRate (p 1).1 (p 0).1 ≤ -(Vortex.lambda/2)
    exact neg_le_neg h
  have hl : 0 < Vortex.lambda/2 := by unfold Vortex.lambda;positivity
  have hARow := polynomial_neutral m hS heS hs₀ hAI (fun s hs=>(hEq s hs).1) (fun s hs=>(hBounds s hs).1)
  have hVRow := polynomial_stable m hS hl (add_nonneg hMS (by positivity)) heS hs₀ hBI hVI hStable
    (fun s hs=>(hEq s hs).2.2) (fun s hs=>(hBounds s hs).2.1)
  have hPRow := polynomial_neutral m hS heP hs₀ hPI (fun s hs=>(hEq s hs).2.1) (fun s hs=>(hBounds s hs).2.2)
  exact ⟨⟨hAA,hVA,hPA,hBI,hAI,hVI,hPI,hD,hEq⟩,fun s hs=>⟨hARow s hs,hVRow s hs,hPRow s hs⟩⟩


private theorem polynomial_prefix {s₀ S s : ℝ} (m : ℕ)
    (hs₀ : 0 ≤ s₀) (hs : s ∈ Icc (0:ℝ) S) :
    (1+s₀+s)^m ≤ (1+s₀)^m*(1+S)^m ∧
    s*(1+s₀+s)^m ≤ (1+s₀)^m*(1+S)^(m+1) := by
  have hS : 0 ≤ S := hs.1.trans hs.2
  have hp : (1+s₀+s)^m ≤ ((1+s₀)*(1+S))^m :=
    pow_le_pow_left₀ (by linarith only [hs₀,hs.1])
      (by nlinarith only [hs.2,mul_nonneg hs₀ hS]) m
  rw [mul_pow] at hp
  refine ⟨hp,?_⟩
  have h := mul_le_mul (hs.2.trans (by linarith : S ≤ 1+S)) hp
    (pow_nonneg (by linarith only [hs₀,hs.1]) m) (by linarith : 0 ≤ 1+S)
  exact h.trans_eq (by rw [pow_succ];ring)

/-- Actual attained component maxima, with their different polynomial
powers. hRows is the proved output above, not a new physical supplier. -/
theorem supremum_rows
    {q L te S MS MP C UY vQuiet eS eP : ℝ} {n N : ℕ} (m : ℕ)
    (hS : 0 ≤ S) (hte : 0 ≤ te) (hMS : 0 ≤ MS) (hMP : 0 ≤ MP)
    (hC : 0 ≤ C) (hUY : 0 ≤ UY) (_hv : 0 ≤ vQuiet) (heS : 0 ≤ eS) (heP : 0 ≤ eP)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (hInt : IntegralData q L te S n N Ω μ Φ)
    (hRows : ∀ s ∈ Icc (0:ℝ) S,
      let D := actualDifference q L te n μ Φ
      |(D s).1.1| ≤ |(D 0).1.1|+s*MS+eS*s*(1+te/tau q L n+s)^m ∧
      |(D s).1.2.2| ≤ Real.exp (-(Vortex.lambda/2)*s)*|(D 0).1.2.2|+
        (MS+vQuiet*C*UY+eS*(1+te/tau q L n+s)^m)/(Vortex.lambda/2) ∧
      |(D s).2.1| ≤ |(D 0).2.1|+s*(C*UY+MP)+eP*s*(1+te/tau q L n+s)^m) :
    let D := actualDifference q L te n μ Φ
    ∃ ta ∈ Icc (0:ℝ) S, ∃ tv ∈ Icc (0:ℝ) S, ∃ tp ∈ Icc (0:ℝ) S,
      (∀ s ∈ Icc (0:ℝ) S, |(D s).1.1| ≤ |(D ta).1.1| ∧
        |(D s).1.2.2| ≤ |(D tv).1.2.2| ∧ |(D s).2.1| ≤ |(D tp).2.1|) ∧
      |(D ta).1.1| ≤ |(D 0).1.1|+S*MS+eS*(1+te/tau q L n)^m*(1+S)^(m+1) ∧
      |(D tv).1.2.2| ≤ |(D 0).1.2.2|+
        (MS+vQuiet*C*UY+eS*(1+te/tau q L n)^m*(1+S)^m)/(Vortex.lambda/2) ∧
      |(D tp).2.1| ≤ |(D 0).2.1|+S*(C*UY+MP)+eP*(1+te/tau q L n)^m*(1+S)^(m+1) := by
  let D := actualDifference q L te n μ Φ
  let A := fun s=>|(D s).1.1|
  let V := fun s=>|(D s).1.2.2|
  let P := fun s=>|(D s).2.1|
  have hAA : ContinuousOn A (Icc (0:ℝ) S) := hInt.1.continuousOn.abs.mono Icc_subset_uIcc
  have hVA : ContinuousOn V (Icc (0:ℝ) S) := hInt.2.1.continuousOn.abs.mono Icc_subset_uIcc
  have hPA : ContinuousOn P (Icc (0:ℝ) S) := hInt.2.2.1.continuousOn.abs.mono Icc_subset_uIcc
  obtain ⟨ta,hta,hMaxA⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hS) hAA
  obtain ⟨tv,htv,hMaxV⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hS) hVA
  obtain ⟨tp,htp,hMaxP⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hS) hPA
  refine ⟨ta,hta,tv,htv,tp,htp,(fun s hs=>⟨hMaxA hs,hMaxV hs,hMaxP hs⟩),?_,?_,?_⟩
  · have h := (hRows ta hta).1
    have hp := mul_le_mul_of_nonneg_left (polynomial_prefix m (div_nonneg hte (tau_pos q L n).le) hta).2 heS
    have ht := mul_le_mul_of_nonneg_right hta.2 hMS
    nlinarith only [h,hp,ht]
  · have h := (hRows tv htv).2.1
    have hp := mul_le_mul_of_nonneg_left (polynomial_prefix m (div_nonneg hte (tau_pos q L n).le) htv).1 heS
    have hl : 0 < Vortex.lambda/2 := by unfold Vortex.lambda;positivity
    have hExp : Real.exp (-(Vortex.lambda/2)*tv) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) htv.1)
    have hInit := mul_le_mul_of_nonneg_right hExp (abs_nonneg (D 0).1.2.2)
    have hTerm := div_le_div_of_nonneg_right (add_le_add_left hp (MS+vQuiet*C*UY)) hl.le
    have hTerm' : (MS+vQuiet*C*UY+eS*(1+te/tau q L n+tv)^m)/(Vortex.lambda/2) ≤
        (MS+vQuiet*C*UY+eS*(1+te/tau q L n)^m*(1+S)^m)/(Vortex.lambda/2) := by
      simpa only [add_comm,add_left_comm,add_assoc,mul_assoc] using hTerm
    exact h.trans (add_le_add (by simpa only [one_mul] using hInit) hTerm')
  · have h := (hRows tp htp).2.2
    have hp := mul_le_mul_of_nonneg_left (polynomial_prefix m (div_nonneg hte (tau_pos q L n).le) htp).2 heP
    have ht := mul_le_mul_of_nonneg_right htp.2 (add_nonneg (mul_nonneg hC hUY) hMP)
    nlinarith only [h,hp,ht]

end EulerLean.Patch.ReceiverFineUnweightedIntegralHelper
