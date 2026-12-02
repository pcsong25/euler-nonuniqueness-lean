import EulerLean.Patch.ReceiverImpulseNumericalPrice
import EulerLean.Patch.PresectionEntryDiscrepancy
import EulerLean.Scales.PresectionComparisonClock

/-! The actual scaled offset on the short clock preceding the next
receiver section, including a compact adjacent donor. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PresectionImpulseRate
open Set Filter MeasureTheory Euler Vortex ConfigurationField FullChartSmooth Scales CorrectedEnergyStatic
open PresectionComparisonClock HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCoarseSlopeC1
open SelectedFineUpperOffsetAffineHelper ActivatedLargerObserverTailBounds CanonicalSpatialRescaling
open WeightedWienerSpace SourceNormalizationJetsC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyMatchedLowerMeanBallDerivativesC1 HierarchyMatchedLowerCenteredFieldC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedAlignedMeanC1
open scoped ENNReal Topology

private theorem short_bounds {q L s : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hs : s ∈ Icc (0:ℝ) 1) (n : ℕ) :
    tau q L n*h L^beta q ≤ 1 ∧ (positionRatio q L n)^2 ≤ 1 ∧
    epsilon q L n*source q L n s ∈ Icc (0:ℝ) 5 := by
  have hL₀ := (L_pos_of_log_eight_le hL).le
  have hτ : tau q L n ≤ 1 := by
    rw [tau_eq_exp,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL₀)
      (add_nonneg (delta_pos hq).le (mul_nonneg (alpha_pos hq).le (sq_nonneg _)))
  have hh := Real.rpow_le_one (h_pos L).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL₀)) (beta_pos hq).le
  have hp := pow_le_one₀ (n:=2) (positionRatio_pos q L n).le ((positionRatio_le_one_eighth hq hL n).trans (by norm_num))
  have hε := epsilon_pos (L_pos_of_log_eight_le hL) q n
  have hε1 : epsilon q L n ≤ 1 := (one_le_div₀ hε).mp
    ((Real.log_nonneg_iff (one_div_pos.mpr hε)).mp (ell_nonneg hq hL n))
  let G := radialRatio L (n+1)^(2*nu q)
  let H := radialRatio L n^(nu q-3)*G
  obtain ⟨_,_,hg,hm⟩ := DeepNeutralTail.decay hq hL₀ n
  have hG : G ≤ 1 := hg.trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL₀) (by positivity)))
  have hH : H ≤ 1 := hm.trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL₀) (by positivity)))
  have hH₀ : 0 ≤ H := mul_nonneg (Real.rpow_nonneg (radialRatio_pos L n).le _) (Real.rpow_nonneg (radialRatio_pos L (n+1)).le _)
  have hd : deep q L n ≤ 2 := by change G+_*H ≤ 2; linarith only [hG,mul_le_one₀ hp hH₀ hH]
  have hr : timeRatio q L n ≤ 1 := (div_le_one (tau_pos q L n)).mpr (HierarchyNeutralTailClock.tau_le hq hL₀ (Nat.le_succ n))
  have hs₀ : 0 ≤ 1+s := add_nonneg zero_le_one hs.1
  have hsrc : 0 ≤ source q L n s := add_nonneg (timeRatio_pos q L n).le (mul_nonneg (deep_nonneg ..) hs₀)
  have hsrc5 : source q L n s ≤ 5 := by
    unfold source
    linarith only [hr,mul_le_mul_of_nonneg_right hd hs₀,hs.2]
  exact ⟨mul_le_one₀ hτ (Real.rpow_nonneg (h_pos L).le _) hh,hp,mul_nonneg hε.le hsrc,
    (mul_le_of_le_one_left hsrc hε1).trans hsrc5⟩

private def factor (Ct Cy Ce Cc Cv : ℝ) : ℝ :=
  1+(32+5*Ct)+(135168*(5+4*Cy)*Ce+368640+12288*Cy)+2048*Cc+Ct*(Ce+64)+2048*Cv

private theorem scalar_price {Ct Cy Ce Cc Cv A p e F X D η : ℝ}
    (ht : 0 ≤ Ct) (hy : 0 ≤ Cy) (hevt : 0 ≤ Ce) (hc : 0 ≤ Cc) (hv : 0 ≤ Cv)
    (hA : A ≤ 1) (hp : p^2 ≤ 1) (he : e ∈ Icc (0:ℝ) 5) (hF : 0 ≤ F) (hX : 0 ≤ X) (hD : 0 ≤ D) :
    (32*A+Ct*e)*X+(135168*A*(5+4*Cy)*Ce*p^2+(368640+12288*Cy)*A)*D+
      2048*Cc*A*F+Ct*e*(Ce*p^2+64)+2048*Cv*p^2*η^2 ≤ factor Ct Cy Ce Cc Cv*(F+X+D+e+η^2) := by
  let W := F+X+D+e+η^2
  let b := 135168*(5+4*Cy)*Ce
  let d := 368640+12288*Cy
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hη := sq_nonneg η
  have he₀ := he.1
  have hXW : X ≤ W := by dsimp only [W]; linarith
  have hDW : D ≤ W := by dsimp only [W]; linarith
  have hFW : F ≤ W := by dsimp only [W]; linarith
  have heW : e ≤ W := by dsimp only [W]; linarith
  have hηW : η^2 ≤ W := by dsimp only [W]; linarith
  have hXc : 32*A+Ct*e ≤ 32+5*Ct := by nlinarith only [hA,mul_le_mul_of_nonneg_left he.2 ht]
  have hDc : 135168*A*(5+4*Cy)*Ce*p^2+d*A ≤ b+d := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_one₀ hA (sq_nonneg p) hp) hb
    dsimp only [b] at h1 ⊢
    nlinarith only [h1,mul_le_of_le_one_right hd hA]
  have hx := (mul_le_mul_of_nonneg_right hXc hX).trans (mul_le_mul_of_nonneg_left hXW (by positivity))
  have hds := (mul_le_mul_of_nonneg_right hDc hD).trans (mul_le_mul_of_nonneg_left hDW (add_nonneg hb hd))
  have hf := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hF hA).trans hFW) (show 0 ≤ 2048*Cc by positivity)
  have htail := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_of_le_one_right hevt hp) 64) (mul_nonneg ht he.1)
  have htail' := mul_le_mul_of_nonneg_left heW (show 0 ≤ Ct*(Ce+64) by positivity)
  have hvar := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hη hp).trans hηW) (show 0 ≤ 2048*Cv by positivity)
  change _ ≤ factor Ct Cy Ce Cc Cv*W
  dsimp only [factor,b,d] at *
  nlinarith only [hx,hds,hf,htail,htail',hvar,hF.trans hFW]

/-- Pay the original offset equation using the two physical tail weights
on the same histories. The price is uniform before the cutoff and has
no provisional bound on the scaled offset. -/
theorem from_query {Ct Cy Cevt Cc Cv : ℝ}
    (hCt : 0 ≤ Ct) (hCy : 0 ≤ Cy) (hEvt : 0 ≤ Cevt) (hCc : 0 ≤ Cc) (hCv : 0 ≤ Cv) :
    ∃ C ≥ (1:ℝ), ∀ {q L δ rn T s κ Λ τStar Cproj Cphase Ccompare Cscaled : ℝ} {n N : ℕ},
    3 ≤ q → Real.log 8 ≤ L → Real.log 2 ≤ 3*alpha q*L → s ≤ 1 →
    let τ := tau q L n
    let t := τ*s
    t ∈ Ioo (0:ℝ) T →
    ∀ (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
      (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
    ActualParameterJetsData q L T n N Ω μ Φ →
    MeanBallDerivativeData q L T κ Λ τStar strength μ n G →
    CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G →
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G →
    FineConfigurationData Cc q L T n μ Φ →
    ActualReceiverCenteredPaths.ChartRows q L T n μ (Φ (Fin.last n)) →
    (∀ j : Fin n, t/tau q L j ≤ τStar) →
    ScaledQueryData q L 0 (T/τ) Cscaled Cevt n μ (Φ (Fin.last n)) →
    ∀ Z : Fin 2 → Plane, FineUpperOffsetData q L δ n (fun _=>N) μ t Z (Φ (Fin.last n)) →
    SelectedSharpFinePatchData q L rn T n N Ω μ →
    (∀ h : Fin 2,(∑ i : Fin 4,variance (μ h n i t)) ≤ 8*Cv*(a q L n)^2) →
    tailWeight q L t N n (μ 0)+tailWeight q L t N n (μ 1) ≤ Ct*(epsilon q L n*source q L n s) →
    let P := fun h z => actualParameters q L (μ h) n (Φ (Fin.last n) h) (τ*z)
    let X := fun z => (positionRatio q L n)⁻¹ • ((P 1 z).2.2-(P 0 z).2.2)
    ∃ v : Plane, HasDerivAt X v s ∧
      ‖v‖ ≤ C*(PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G t+epsilon q L n*source q L n s+(eta q L n)^2) := by
  refine ⟨factor Ct Cy Cevt Cc Cv,?_,?_⟩
  · dsimp only [factor]; nlinarith only [hCt,hCy,hEvt,hCc,hCv,mul_nonneg hCy hEvt,mul_nonneg hCt hEvt]
  intro q L δ rn T s κ Λ τStar Cproj Cphase Ccompare Cscaled n N hq hL hSc hs1
  dsimp only
  intro ht Ω μ Φ G hJets hMean hCentered hActual hFine hRows hClock hScaled Z hUpper hSharp hVar hTail
  let τ := tau q L n
  let t := τ*s
  have hτ := tau_pos q L n
  have hs₀ : 0 ≤ s := nonneg_of_mul_nonneg_right ht.1.le hτ
  obtain ⟨hA,hp,he⟩ := short_bounds hq hL ⟨hs₀,hs1⟩ n
  have htC : t ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self ht
  have hPar (h : Fin 2) := (hRows t htC h).2
  have hEta (j : Fin n) : eta q L j ≤ 1 := ((SourceEtaSmall.eta_le_etaStar hq (L_pos_of_log_eight_le hL).le j).trans
    (etaStar_le_one hq (L_pos_of_log_eight_le hL).le))
  have hObs : time 0 τ s=t := zero_add _
  obtain ⟨_,_,_,_,_,_,_,v,hv,_,hb,_⟩ := ReceiverActualImpulseRow.at_query hq hL hSc hCy Ω μ Φ G
    hJets hMean hCentered hActual hEta ht hClock (fun h=>(hPar h).1) (fun h=>(hPar h).2.1)
    (fun h=>(hPar h).2.2) hScaled Z hUpper hSharp hObs
  have hAge : t/τ ≤ 1 := (mul_div_cancel_left₀ s hτ.ne').le.trans hs1
  have hPrice := ReceiverImpulseNumericalPrice.with_majorant (tinObs:=0) (sObs:=s) (κ:=κ) (Λ:=Λ)
    hCy hEvt hCv (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩) htC hAge μ Φ G hFine Z hUpper hVar hTail
  simp only [one_mul,mul_one] at hPrice
  have hE : 0 ≤ coordinateMaximum q L κ Λ μ n Φ G t := by unfold coordinateMaximum; positivity
  refine ⟨v,by simpa only [time,zero_add] using hv,?_⟩
  let P := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  have hPay := scalar_price (η:=eta q L n) hCt hCy hEvt hCc hCv hA hp he
    (norm_nonneg (P 1-P 0)) (norm_nonneg ((positionRatio q L n)⁻¹ • ((P 1).2.2-(P 0).2.2))) hE
  apply hb.trans (hPrice.trans _)
  simpa only [time,zero_add,PresectionEntryDiscrepancy.size,P,t,τ] using hPay

end EulerLean.Patch.PresectionImpulseRate
