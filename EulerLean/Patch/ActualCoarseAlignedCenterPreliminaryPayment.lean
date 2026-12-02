import EulerLean.Patch.ActualCoarseTailBoundPayment
import EulerLean.Patch.HierarchyQuietSelectedFineSharpPatchC1

/-! Numerical preliminary payment of the actual aligned-center budget.
The surviving A_n*p_n^2 configuration price is paid by a fixed coefficient,
while the different p_n^2 impulse coefficient stays explicit. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualCoarseAlignedCenterPreliminaryPayment
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open HierarchyQuietSelectedLowerCoordinateC1 SourceNormalizationJetsC1
open scoped ENNReal Topology

def feedback (M C Cy Cp : ℝ) : ℝ :=
  (17/16)*Cp+C*M+811008+589824*Cy+
    (7072+204*Cy+270336*(5+4*Cy))+
    (C/4)*(2171904+9216*Cy+24576*Cy+12976128)

/-- One threshold, after the fixed constants and before every pair of
hierarchy indices or finite cutoff. -/
theorem eventually_feedback {q M C Cy Cp ε : ℝ} (hq : 3 ≤ q)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hCp : 0 ≤ Cp) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ j n : ℕ, j < n →
      feedback M C Cy Cp*(tau q L n/tau q L j+tau q L n*h L^beta q) < ε := by
  apply ActualCoarsePatchFeedback.eventually_feedback hq _ hε
  unfold feedback
  positivity

/-- No A_n/p_n estimate is used. The fixed-F term and the impulse term
are distinct; the actual source p_n^3 contribution is also retained. -/
theorem scalar_payment {M C Cy Cp Cf Cv Cc Cgap x y z r p a e E F Xi D w Q V B8 B16 : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hCp : 0 ≤ Cp)
    (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv) (hCc : 0 ≤ Cc) (hGap : 0 ≤ Cgap)
    (hx : 0 ≤ x) (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) p)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hXi : 0 ≤ Xi)
    (hD : D ≤ p*Xi) (hw : w ∈ Icc (0:ℝ) (1/16))
    (hQ : Q ≤ 4*Cc*F) (hV : V ≤ 16*Cv) (hB16 : 0 ≤ B16) :
    let H := (4*((542720+2048*Cy)*y+(6144*Cy+3244032*z^2)*x)+1024*(1+Cy)*y)*E+
      256*Cf*p^3*F+5632*e^2*V+4*B16
    let P := x*r*((17/16)*Cp+z^2*(C*M+811008+589824*Cy))
    (P+(7072+204*Cy+270336*(5+4*Cy))*y)*E+(C/4)*r*z^4*H+
      a*(8*D+64*w*Q+Cgap*e^2*V)+(10*p^3+256*y*p^2)*Q+480*e^2*V+B8 ≤
    feedback M C Cy Cp*(x+y)*E+(64*C*Cf+40*Cc)*p^3*F+
      1040*Cc*F+8*p^2*Xi+(22528*C+16*Cgap+7680)*Cv*e^2+C*B16+B8 := by
  dsimp only
  have hy0 := hy.1
  have hz0 := hz.1
  have hr0 := hr.1
  have hp0 := hp.1
  have ha0 := ha.1
  have hw0 := hw.1
  let S := 2171904+9216*Cy
  let J := 24576*Cy+12976128
  let A := (17/16)*Cp+C*M+811008+589824*Cy
  let R := 7072+204*Cy+270336*(5+4*Cy)
  let Z := 256*Cf*p^3*F+90112*Cv*e^2+4*B16
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hz2 : z^2 ≤ 1 := pow_le_one₀ hz.1 hz.2
  have hz4 : z^4 ≤ 1 := pow_le_one₀ hz.1 hz.2
  have hp2 : p^2 ≤ 1 := pow_le_one₀ hp.1 hp.2
  have ha1 : a ≤ 1 := ha.2.trans hp.2
  have hP : x*r*((17/16)*Cp+z^2*(C*M+811008+589824*Cy)) ≤ x*A := by
    have hInside := mul_le_of_le_one_left (show 0 ≤ C*M+811008+589824*Cy by positivity) hz2
    have hFirst := mul_le_mul_of_nonneg_left (add_le_add_left hInside ((17/16)*Cp))
      (mul_nonneg hx hr.1)
    have hSecond := mul_le_mul_of_nonneg_left hr.2 (mul_nonneg hx hA)
    dsimp only [A] at *
    nlinarith only [hFirst,hSecond]
  have hBase : (x*r*((17/16)*Cp+z^2*(C*M+811008+589824*Cy))+R*y)*E ≤
      (A+R)*(x+y)*E := by
    have h0 := mul_le_mul_of_nonneg_right hP hE
    nlinarith only [h0,mul_nonneg (mul_nonneg hA hy.1) hE,mul_nonneg (mul_nonneg hR hx) hE]
  have hH : (4*((542720+2048*Cy)*y+(6144*Cy+3244032*z^2)*x)+1024*(1+Cy)*y)*E+
      256*Cf*p^3*F+5632*e^2*V+4*B16 ≤ (S*y+J*x)*E+Z := by
    have h0 := mul_le_mul_of_nonneg_left hz2 (show 0 ≤ 12976128*x*E by positivity)
    have h1 := mul_le_mul_of_nonneg_left hV (show 0 ≤ 5632*e^2 by positivity)
    dsimp only [S,J,Z]
    nlinarith only [h0,h1]
  have hCoeff : 0 ≤ (C/4)*r*z^4 := by positivity
  have hCoeff1 : (C/4)*r*z^4 ≤ C/4 := by
    have h0 : r*z^4 ≤ 1 := mul_le_one₀ hr.2 (pow_nonneg hz.1 _) hz4
    nlinarith only [mul_le_mul_of_nonneg_left h0 (show 0 ≤ C/4 by positivity)]
  have hHpos : 0 ≤ (S*y+J*x)*E+Z := by dsimp only [Z]; positivity
  have hHpay := mul_le_mul_of_nonneg_left hH hCoeff
  have hMajor := mul_le_mul_of_nonneg_right hCoeff1 hHpos
  have hCross : (S*y+J*x)*E+Z ≤ (S+J)*(x+y)*E+Z := by
    nlinarith only [mul_nonneg (mul_nonneg hS hx) hE,mul_nonneg (mul_nonneg hJ hy.1) hE]
  have hGrad := hHpay.trans (hMajor.trans (mul_le_mul_of_nonneg_left hCross
    (show 0 ≤ C/4 by positivity)))
  have hDpay : a*(8*D) ≤ 8*p^2*Xi := by
    have h0 := mul_le_mul_of_nonneg_left hD (show 0 ≤ 8*a by positivity)
    have h1 := mul_le_mul_of_nonneg_left ha.2 (show 0 ≤ 8*p*Xi by positivity)
    nlinarith only [h0,h1]
  have hWpay : a*(64*w*Q) ≤ 16*Cc*F := by
    have h0 := mul_le_mul_of_nonneg_left hQ (show 0 ≤ a*64*w by positivity)
    have h1 : a*w ≤ 1/16 := (mul_le_of_le_one_left hw.1 ha1).trans hw.2
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 256*Cc*F by positivity)
    nlinarith only [h0,h2]
  have hVpay : a*(Cgap*e^2*V) ≤ 16*Cgap*Cv*e^2 := by
    have h0 := mul_le_mul_of_nonneg_left hV (show 0 ≤ a*Cgap*e^2 by positivity)
    have h1 := mul_le_mul_of_nonneg_left ha1 (show 0 ≤ 16*Cgap*Cv*e^2 by positivity)
    nlinarith only [h0,h1]
  have hFine : (10*p^3+256*y*p^2)*Q ≤ 40*Cc*p^3*F+1024*Cc*F := by
    have h0 := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 10*p^3+256*y*p^2 by positivity)
    have h1 : y*p^2 ≤ 1 := mul_le_one₀ hy.2 (sq_nonneg _) hp2
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1024*Cc*F by positivity)
    nlinarith only [h0,h2]
  have hVar := mul_le_mul_of_nonneg_left hV (show 0 ≤ 480*e^2 by positivity)
  have hSum := add_le_add (add_le_add (add_le_add (add_le_add hBase hGrad)
    (add_le_add (add_le_add hDpay hWpay) hVpay)) hFine) hVar
  dsimp only [feedback,A,R,S,J,Z] at hSum ⊢
  nlinarith only [hSum]


/-- BOTH histories keep their OWN finite cutoff and original physical t. -/
def tail (q L t : ℝ) (N : Fin 2 → ℕ) (n : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (A B : ℝ) : ℝ :=
  ∑ h : Fin 2, (A*(tau q L n/(R L n)^3)*
    (∑ j ∈ Finset.Ico (n+1) (N h+1), ‖HierarchyQuietSelectedNeutralUpperC1.impulse q L (μ h) j t‖)+
    B*(tau q L n/(R L n)^4)*
      (∑ j ∈ Finset.Ico (n+1) (N h+1), Gamma q L j*HierarchyQuietSelectedNeutralUpperC1.groupedCost (μ h) j t))

private theorem tail_compare {q L t : ℝ} (N : Fin 2 → ℕ) (n : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (hV : ∀ h j, j ≤ N h → ∀ i, 0 ≤ variance (μ h j i t)) :
    0 ≤ tail q L t N n μ 16 96 ∧ tail q L t N n μ 8 32 ≤ tail q L t N n μ 16 96 := by
  have hi (h : Fin 2) : 0 ≤ ∑ j ∈ Finset.Ico (n+1) (N h+1),
      ‖HierarchyQuietSelectedNeutralUpperC1.impulse q L (μ h) j t‖ := by positivity
  have hc (h : Fin 2) : 0 ≤ ∑ j ∈ Finset.Ico (n+1) (N h+1),
      Gamma q L j*HierarchyQuietSelectedNeutralUpperC1.groupedCost (μ h) j t := by
    apply Finset.sum_nonneg
    intro j hj
    have hVar : 0 ≤ ∑ i : Fin 4, variance (μ h j i t) :=
      Finset.sum_nonneg (fun i _ => hV h j (by have := (Finset.mem_Ico.mp hj).2; omega) i)
    apply mul_nonneg (Gamma_pos q L j).le
    unfold HierarchyQuietSelectedNeutralUpperC1.groupedCost
    positivity
  have h3 : 0 ≤ tau q L n/(R L n)^3 := div_nonneg (tau_pos q L n).le (pow_pos (R_pos L n) _).le
  have h4 : 0 ≤ tau q L n/(R L n)^4 := div_nonneg (tau_pos q L n).le (pow_pos (R_pos L n) _).le
  constructor
  · unfold tail
    exact Finset.sum_nonneg (fun h _ => by have := hi h; have := hc h; positivity)
  · unfold tail
    apply Finset.sum_le_sum
    intro h _
    nlinarith only [mul_nonneg h3 (hi h),mul_nonneg h4 (hc h)]

/-- The weak preliminary row is fixed before the hierarchy indices. The
fine impulse, genuine cubic term, and fixed-F term remain distinct. -/
def price (q L M C Cy Cp Cf Cv Cc Cgap : ℝ) (n j : ℕ) (E F Xi Tail : ℝ) : ℝ :=
  feedback M C Cy Cp*(tau q L n/tau q L j+tau q L n*h L^beta q)*E+
    (64*C*Cf+40*Cc)*(positionRatio q L n)^3*F+1040*Cc*F+
    8*(positionRatio q L n)^2*Xi+(22528*C+16*Cgap+7680)*Cv*(eta q L n)^2+(C+1)*Tail

/-- Apply the numerical payment to the genuine SAME-history center jets.
Actual per-tag AE positivity supplies every donor's variance positivity;
FineConfigurationData and the honest two variance stops pay Q and V.
Tail may be the literal own-cutoff sum or any separately verified bound. -/
theorem at_time
    {cGap q L T κ Λ M C τStar Cp Cy Cfine Cphase Ccompare Cc Cv Tail : ℝ} {n : ℕ}
    (hcGap : 0 < cGap) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hCy : 0 ≤ Cy) (hM : 0 ≤ M) (hC : 0 ≤ C) (hCp : 0 ≤ Cp)
    (hCfine : 0 ≤ Cfine) (hCc : 0 ≤ Cc) (hCv : 0 ≤ Cv)
    (hη : ∀ j : Fin n, eta q L j ≤ 1)
    (N : Fin 2 → ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → WeightedWienerSpace.Space ℤ)
    (hAligned : HierarchyMatchedLowerAlignedCenterC1.AlignedCenterData cGap q L T κ Λ ((1/2:ℝ)/4)
      M C (1/2) τStar Cp N ConfigurationField.strength μ n G)
    (hActual : ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hPaid : HierarchyQuietSelectedCoarseComparisonC1.PaidFullGradientCoordinateData q L T κ Λ τStar Cy Cfine N μ n Φ G)
    (hFine : HierarchyQuietSelectedCoarseSlopeC1.FineConfigurationData Cc q L T n μ Φ)
    (k : Fin n) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) (hClock : ∀ j : Fin n, t/tau q L j ≤ τStar)
    (hBoxK : ∀ h, (actualParameters q L (μ h) k (Φ k.castSucc h) t).1 ∈ smallSaddleBox)
    (hOffK : ∀ h, ‖(actualParameters q L (μ h) k (Φ k.castSucc h) t).2.2‖ ≤ 1/16)
    (hAxesK : ∀ h, CenteredChart.axesCLM (fun i => center (CanonicalSpatialRescaling.density (d q L k) 1 (μ h k i t)))=
      FullChartSmooth.inverseTuple (actualParameters q L (μ h) k (Φ k.castSucc h) t))
    (hBoxN : ∀ h, (actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1 ∈ smallSaddleBox)
    (hOffN : ∀ h, ‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖ ≤ 1/16)
    (hAxesN : ∀ h, CenteredChart.axesCLM (fun i => center (CanonicalSpatialRescaling.density (d q L n) 1 (μ h n i t)))=
      FullChartSmooth.inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t))
    (hVar : ∀ h : Fin 2, (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*Cv*(a q L n)^2)
    (hPos : ∀ h j, j ≤ N h → ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ h j i t x)
    (hTail : tail q L t N n μ 16 96 ≤ Tail)
    (tin s : ℝ) (hTime : time tin (tau q L n) s=t) :
    let r := fun z => HierarchyAlignedPositions.alignedCenterDifference L (fun h m i => center (μ h m i z)) n k
    let pn := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) t
    let xi := (positionRatio q L n)⁻¹ • ((pn 1).2.2-(pn 0).2.2)
    let Cgap := HierarchyCentroidAverage.hessianConstant cGap/4+12/cGap^3
    let P := price q L M C Cy Cp Cfine Cv Cc Cgap n k (coordinateMaximum q L κ Λ μ n Φ G t)
      ‖pn 1-pn 0‖ ‖xi‖ Tail
    HierarchyMatchedLowerAlignedCenterC1.AlignedCenterData cGap q L T κ Λ ((1/2:ℝ)/4)
      M C (1/2) τStar Cp N ConfigurationField.strength μ n G ∧
    HasDerivAt (fun z => r (time tin (tau q L n) z))
      (deriv (fun z => r (tau q L n*z)) (t/tau q L n)) s ∧
    ‖deriv (fun z => r (time tin (tau q L n) z)) s‖ ≤ P ∧
    ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      (‖r (time tin (tau q L n) (s+h))‖-‖r (time tin (tau q L n) s)‖)/h < P+ε := by
  dsimp only
  have hRaw := SelectedActualAlignedMeanWeightedPaymentHelper.aligned_mean_observed_slope_from_packets
    hq hL hScale hCy hM hC hCp hη N μ Φ G hAligned hActual hPaid k t ht hClock
    hBoxK hOffK hAxesK hBoxN hOffN hAxesN tin s hTime
  let p := positionRatio q L n
  let pn := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let xi := p⁻¹ • ((pn 1).2.2-(pn 0).2.2)
  let E := coordinateMaximum q L κ Λ μ n Φ G t
  let Q := HierarchyNthSourceGradientClock.shapeDifference q L n (fun i => μ 0 n i t) (fun i => μ 1 n i t)
  let V := HierarchyNthSourceGradientClock.varianceFactor q L n (fun i => μ 0 n i t) (fun i => μ 1 n i t)
  let Cgap := HierarchyCentroidAverage.hessianConstant cGap/4+12/cGap^3
  have hL0 : 0 ≤ L := (L_pos_of_log_eight_le hL).le
  have hp0 : 0 < p := positionRatio_pos q L n
  have hp1 : p ≤ 1 := (positionRatio_le_one_eighth hq hL n).trans (by norm_num)
  have hτ1 : tau q L n ≤ 1 := by
    have hδ := (delta_pos hq).le
    have hα := (Scales.alpha_pos hq).le
    rw [tau_eq_exp]
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL0)
      (add_nonneg hδ (mul_nonneg hα (sq_nonneg _)))
  have hh1 : h L^beta q ≤ 1 := Real.rpow_le_one (h_pos L).le
    (by rw [Scales.h,Real.exp_le_one_iff]; exact neg_nonpos.mpr hL0) (beta_pos hq).le
  have hA1 : tau q L n*h L^beta q ≤ 1 := mul_le_one₀ hτ1 (Real.rpow_nonneg (h_pos L).le _) hh1
  have hR : R L n ≤ R L k := by
    unfold R
    apply Real.exp_le_exp.mpr
    have hk : (k:ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr k.isLt.le
    nlinarith only [mul_nonneg hL0 (sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg k.val) hk 2))]
  have hRatio : d q L n/R L k ≤ p :=
    div_le_div_of_nonneg_left (d_pos q L n).le (R_pos L n) hR
  have hD : ‖(pn 1).2.2-(pn 0).2.2‖ ≤ p*‖xi‖ := by
    have hEq : p • xi = (pn 1).2.2-(pn 0).2.2 := by
      dsimp only [xi]; rw [smul_smul,mul_inv_cancel₀ hp0.ne',one_smul]
    rw [← hEq,norm_smul,Real.norm_eq_abs,abs_of_pos hp0]
  have hQ : Q ≤ 4*Cc*‖pn 1-pn 0‖ := (hFine t (Ioo_subset_Icc_self ht)).2.2.2.2.2.2
  have hV : V ≤ 16*Cv := by
    unfold V HierarchyNthSourceGradientClock.varianceFactor
    apply (div_le_iff₀ (sq_pos_of_pos (a_pos q L n))).mpr
    nlinarith only [hVar 0,hVar 1]
  have hPosVar (h : Fin 2) (j : ℕ) (hj : j ≤ N h) (i : Fin 4) : 0 ≤ variance (μ h j i t) := by
    apply integral_nonneg_of_ae
    filter_upwards [hPos h j hj i] with x hx
    exact mul_nonneg hx (sq_nonneg _)
  obtain ⟨hB0,hB8⟩ := tail_compare N n μ hPosVar
  have hNum := scalar_payment (M:=M) (C:=C) (Cy:=Cy) (Cp:=Cp) (Cf:=Cfine) (Cv:=Cv) (Cc:=Cc)
    (Cgap:=Cgap) (x:=tau q L n/tau q L k) (y:=tau q L n*h L^beta q)
    (z:=eta q L k) (r:=d q L k/R L k) (p:=p) (a:=d q L n/R L k) (e:=eta q L n)
    (E:=E) (F:=‖pn 1-pn 0‖) (Xi:=‖xi‖) (D:=‖(pn 1).2.2-(pn 0).2.2‖) (w:=‖(pn 0).2.2‖)
    (Q:=Q) (V:=V) (B8:=tail q L t N n μ 8 32) (B16:=tail q L t N n μ 16 96)
    hM hC hCy hCp hCfine hCv hCc (by unfold Cgap HierarchyCentroidAverage.hessianConstant; positivity)
    (div_pos (tau_pos q L n) (tau_pos q L k)).le
    ⟨mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _),hA1⟩ ⟨(eta_pos q L k).le,hη k⟩
    ⟨(positionRatio_pos q L k).le,(positionRatio_le_one_eighth hq hL k).trans (by norm_num)⟩ ⟨hp0.le,hp1⟩
    ⟨(div_pos (d_pos q L n) (R_pos L k)).le,hRatio⟩ (by unfold E coordinateMaximum; positivity) (norm_nonneg _) (norm_nonneg _)
    hD ⟨norm_nonneg _,hOffN 0⟩ hQ hV hB0
  have hTailPay : C*tail q L t N n μ 16 96+tail q L t N n μ 8 32 ≤ (C+1)*Tail := by
    have h0 := mul_le_mul_of_nonneg_left hTail hC
    linarith only [h0,hB8.trans hTail]
  have hPaidNum := hNum.trans (show _ ≤ price q L M C Cy Cp Cfine Cv Cc Cgap n k E ‖pn 1-pn 0‖ ‖xi‖ Tail by
    unfold price
    simp only [p]
    linarith only [hTailPay])
  have hBudget := hPaidNum
  simp only [tail,Fin.sum_univ_two,HierarchyQuietSelectedNeutralUpperC1.impulse,
    HierarchyQuietSelectedNeutralUpperC1.groupedCost,price,E,p,pn,Q,V,Cgap,xi,add_assoc] at hBudget
  have hRNorm := hRaw.2.2.1
  simp only [add_assoc] at hRNorm
  refine ⟨hRaw.1.1,hRaw.2.1,?_,?_⟩
  · simpa only [price,add_assoc] using hRNorm.trans hBudget
  · intro ε hε
    filter_upwards [hRaw.2.2.2 ε hε] with h hh
    have hNew := add_le_add hBudget (show ε ≤ ε from le_rfl)
    simp only [add_assoc] at hh
    simp only [add_assoc] at hNew
    simpa only [price,add_assoc] using hh.trans_le hNew

end EulerLean.Patch.ActualCoarseAlignedCenterPreliminaryPayment
