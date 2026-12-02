import EulerLean.Patch.OriginalUnweightedFineRows
import EulerLean.Patch.ReceiverFineFeedbackPayment

/-! Source pp56–57: original unit-weight fine feedback and its polynomial margins. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalUnweightedFineFeedback
open Set Filter MeasureTheory Euler Vortex Scales ReceiverMaterialSupremum ReceiverFineWeightedIntegral
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open scoped Topology
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CorrectedEnergyStatic CanonicalSpatialRescaling ClusterCorrectedTransport
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1 HierarchyQuietSelectedLowerShapeC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedNeutralUpperC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedStableRateC1 SelectedFineTriangularWeightedRemainderHelper WeightedWienerSpace
open ReceiverFineWeightedIntegral ActivatedLargerObserverTailBounds ActivatedDeepGradientTails
open QuietHierarchyEulerParameterFamily (Parameters)
open ReceiverMaterialSupremum
open SelectedFineTriangularComparisonHelper SelectedFinePhaseComparisonHelper
open ReceiverFineUnweightedIntegralHelper
open scoped ENNReal Topology



/-- Three actual unweighted auxiliary magnitudes, kept separately. -/
def auxiliary (v : Components) : NNReal := v.action+v.stable+v.coarse

private def coefficient (Cq Cl evt Cy α A H : ℝ) : ℝ :=
  2*Cq*α^2*(evt*α^2*H+1)+(2*Cq*evt*A*H+32*Cl*A)+135168*Cl*A*(5+4*Cy)

private def coefficientConstant (Cq Cl evt Cy : ℝ) : ℝ :=
  1+2*Cq*(evt+1)+(2*Cq*evt+32*Cl)+135168*Cl*(5+4*Cy)

/-- Finite coefficient algebra for the literal unit-weight price. -/
private theorem unit_price {Cq Cl Cp Cv evt Cy α A H η : ℝ}
    (hq : 0 ≤ Cq) (hl : 0 ≤ Cl) (hev : 0 ≤ evt) (hy : 0 ≤ Cy)
    (_hα : 0 ≤ α) (hα₁ : α ≤ 1) (hA : 0 ≤ A) (hH : 0 ≤ H) (v : Components) :
    feedbackPrice Cq Cl Cp Cv α A η evt Cy H 1 v.impulse
      ((v.expanding:ℝ)+auxiliary v+v.angle+α*v.impulse) (auxiliary v) ≤
      coefficient Cq Cl evt Cy α A H*ReceiverFineFeedbackPayment.total v+16*Cp*Cv*η^2 := by
  have hX := v.impulse.coe_nonneg
  have hY := (auxiliary v).coe_nonneg
  have hU := v.expanding.coe_nonneg
  have hP := v.angle.coe_nonneg
  have hT : ReceiverFineFeedbackPayment.total v=(v.expanding:ℝ)+auxiliary v+v.angle+v.impulse := by
    simp only [ReceiverFineFeedbackPayment.total,errors,auxiliary,NNReal.coe_add]
    ring
  have hXi : (v.impulse:ℝ) ≤ ReceiverFineFeedbackPayment.total v := by rw [hT];linarith
  have hF : (v.expanding:ℝ)+auxiliary v+v.angle+α*v.impulse ≤ ReceiverFineFeedbackPayment.total v := by
    have h := mul_le_of_le_one_left hX hα₁
    rw [hT]
    linarith only [h]
  have hY' : (auxiliary v:ℝ) ≤ ReceiverFineFeedbackPayment.total v := by rw [hT];linarith
  have h₁ := mul_le_mul_of_nonneg_left hXi (by positivity : 0 ≤ 2*Cq*α^2*(evt*α^2*H+1))
  have h₂ := mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 2*Cq*evt*A*H+32*Cl*A)
  have h₃ := mul_le_mul_of_nonneg_left hY' (by positivity : 0 ≤ 135168*Cl*A*(5+4*Cy))
  dsimp only [feedbackPrice,coefficient]
  nlinarith only [h₁,h₂,h₃]

/-- The source-scale coefficient retains its actual native age. -/
private theorem coefficient_bound {Cq Cl evt Cy α A W H : ℝ}
    (hq : 0 ≤ Cq) (hl : 0 ≤ Cl) (hev : 0 ≤ evt) (hy : 0 ≤ Cy)
    (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hA : 0 ≤ A) (hAW : A ≤ W) (hH : 0 ≤ H) :
    coefficient Cq Cl evt Cy α A H ≤ coefficientConstant Cq Cl evt Cy*(1+H)*(W+α^2) := by
  let b := W+α^2
  let kI := 2*Cq*(evt+1)
  let kF := 2*Cq*evt+32*Cl
  let kE := 135168*Cl*(5+4*Cy)
  have hW : 0 ≤ W := hA.trans hAW
  have hb : 0 ≤ b := add_nonneg hW (sq_nonneg _)
  have hp : α^2 ≤ 1 := pow_le_one₀ hα hα₁
  have hbr : evt*α^2*H+1 ≤ (evt+1)*(1+H) := by
    have h := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hH hp) hev
    nlinarith only [h,hH,hev]
  have hI : 2*Cq*α^2*(evt*α^2*H+1) ≤ kI*((1+H)*b) := by
    have h := mul_le_mul (le_add_of_nonneg_left hW : α^2 ≤ b) hbr (by positivity) hb
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Cq)
    dsimp only [kI]
    nlinarith only [h']
  have hAb : A ≤ b := hAW.trans (le_add_of_nonneg_right (sq_nonneg _))
  have hAH : A*H ≤ (1+H)*b :=
    (mul_le_mul hAb (by linarith : H ≤ 1+H) hH hb).trans_eq (mul_comm _ _)
  have hA' : A ≤ (1+H)*b := hAb.trans (le_mul_of_one_le_left hb (by linarith))
  have hF : 2*Cq*evt*A*H+32*Cl*A ≤ kF*((1+H)*b) := by
    have h₁ := mul_le_mul_of_nonneg_left hAH (by positivity : 0 ≤ 2*Cq*evt)
    have h₂ := mul_le_mul_of_nonneg_left hA' (by positivity : 0 ≤ 32*Cl)
    dsimp only [kF]
    nlinarith only [h₁,h₂]
  have hE := mul_le_mul_of_nonneg_left hA' (show 0 ≤ kE by dsimp only [kE];positivity)
  have hbH : 0 ≤ (1+H)*b := mul_nonneg (by linarith) hb
  dsimp only [coefficient,coefficientConstant,kI,kF,kE,b] at *
  nlinarith only [hI,hF,hE,hbH]

/-- A source-shaped fine feedback coefficient, with two clock powers. -/
def deltaFine (D q L : ℝ) (n : ℕ) (S : ℝ) : ℝ :=
  D*(1+S)^2*(ReferenceBox.width q L n+(positionRatio q L n)^2)

/-- One uniform scale pays every fixed polynomial loss in deltaFine. -/
private theorem delta_uniform {q Cs D tol : ℝ} (hq : 3 ≤ q) (hCs : 0 ≤ Cs)
    (hD : 0 < D) (htol : 0 < tol) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ∀ S : ℝ, 0 ≤ S → S ≤ Cs*(1+ell q L n) →
      (1+S)^m*deltaFine D q L n S ≤ tol := by
  let K := D*(Cs+1)^(m+2)
  have hK : 0 < K := mul_pos hD (pow_pos (by linarith) _)
  filter_upwards [ReceiverComparisonMargins.comparison hq (div_pos htol hK) (m+2),
    eventually_ge_atTop (Real.log 8)] with L hPay hL
  intro n S hS hEnd
  let T := 1+S
  let b := ReferenceBox.width q L n+(positionRatio q L n)^2
  have hℓ := ell_nonneg hq hL n
  have hT : 0 ≤ T := by dsimp only [T];linarith
  have hB : 0 ≤ b := add_nonneg (add_nonneg (mul_nonneg (tau_pos q L n).le
    (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)) (sq_nonneg _)
  have hTB : T ≤ (Cs+1)*(1+ell q L n) := by dsimp only [T];nlinarith only [hEnd,hℓ]
  have hpow := pow_le_pow_left₀ hT hTB (m+2)
  rw [mul_pow] at hpow
  have hV : 0 ≤ (eta q L n)^2/epsilon q L n :=
    div_nonneg (sq_nonneg _) (epsilon_pos (L_pos_of_log_eight_le hL) q n).le
  have hSmall : (1+ell q L n)^(m+2)*b ≤ tol/K :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hV) (by positivity)).trans (hPay n)
  have hMul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hB) hD.le
  have hDone := mul_le_mul_of_nonneg_left hSmall hK.le
  calc
    _ = D*T^(m+2)*b := by dsimp only [deltaFine,T,b];rw [pow_add];ring
    _ ≤ K*((1+ell q L n)^(m+2)*b) := by dsimp only [K];nlinarith only [hMul]
    _ ≤ K*(tol/K) := hDone
    _ = tol := mul_div_cancel₀ _ hK.ne'

/-- The original fine endpoint bounds give the two source-shaped fine rows.
Only feedback from phase is small; its shape-to-phase coefficient stays order one. -/
private theorem reduce_fine {A C KS KP K Vcoef : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hKS : 0 ≤ KS) (hKP : 0 ≤ KP)
    (hK : 0 ≤ K) (hV : 0 ≤ Vcoef) :
    ∃ Cf ≥ (1:ℝ), ∃ D > (0:ℝ), ∀ (v : Components) {ε η age S h b a₀ v₀ p₀ MS MP vQ : ℝ},
    0 ≤ ε → 0 ≤ age → age ≤ 1 → 0 ≤ S → 0 ≤ h → 0 ≤ b →
    (v.expanding:ℝ) ≤ h → a₀ ≤ ε → v₀ ≤ ε → p₀ ≤ ε → vQ*C ≤ Vcoef*b →
    MS ≤ 2*K*(1+S)*b*ReceiverFineFeedbackPayment.total v+KS*η^2 →
    MP ≤ 2*K*(1+S)*b*ReceiverFineFeedbackPayment.total v+KP*η^2 →
    let T := 1+S
    let Y := (auxiliary v:ℝ)
    let δ := D*T^2*b
    δ ≤ 1 →
    (v.action:ℝ) ≤ a₀+S*MS+(A*ε)*(1+age)^2*T^3 →
    (v.stable:ℝ) ≤ v₀+(MS+vQ*C*((v.expanding:ℝ)+Y)+(A*ε)*(1+age)^2*T^2)/(lambda/2) →
    (v.angle:ℝ) ≤ p₀+S*(C*((v.expanding:ℝ)+Y)+MP)+(A*ε)*(1+age)^2*T^3 →
    (v.action:ℝ)+v.stable ≤ Cf*(ε+η^2)*T^3+δ*(h+Y+v.angle+v.impulse) ∧
      (v.angle:ℝ) ≤ Cf*T*(h+Y)+Cf*(ε+η^2)*T^3+δ*(Y+v.angle+v.impulse) := by
  let J := 1/(lambda/2)
  have hJ : 0 < J := one_div_pos.mpr (half_pos lambda_pos)
  let Cf := 3+C+(KS+KP+4*A)*(1+J)
  let D := 1+2*K*(1+J)+J*Vcoef
  have hCf : 1 ≤ Cf := by
    have hn : 0 ≤ (KS+KP+4*A)*(1+J) := by positivity
    dsimp only [Cf];linarith only [hn,hC]
  have hD : 0 < D := by dsimp only [D];positivity
  refine ⟨Cf,hCf,D,hD,?_⟩
  intro v ε η age S h b a₀ v₀ p₀ MS MP vQ hε ha₀ ha₁ hS hh hb hU hIA hIV hIP hQ hMS hMP
  dsimp only
  intro hδ hAct hStable hPhase
  let T := 1+S
  let Y := (auxiliary v:ℝ)
  let R := ReceiverFineFeedbackPayment.total v
  let δ := D*T^2*b
  have hT : 1 ≤ T := by dsimp only [T];linarith
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hY : 0 ≤ Y := (auxiliary v).coe_nonneg
  have hX := v.impulse.coe_nonneg
  have hP := v.angle.coe_nonneg
  have hU₀ := v.expanding.coe_nonneg
  have hR : R=(v.expanding:ℝ)+Y+v.angle+v.impulse := by
    dsimp only [R,Y,ReceiverFineFeedbackPayment.total,errors,auxiliary,NNReal.coe_add]
    ring
  have hR₀ : 0 ≤ R := by rw [hR];positivity
  have hUR : (v.expanding:ℝ)+Y ≤ R := by rw [hR];linarith only [hP,hX]
  have hRh : R ≤ h+Y+v.angle+v.impulse := by rw [hR];linarith only [hU]
  have hT2 : 1 ≤ T^2 := one_le_pow₀ hT
  have hT3 : 1 ≤ T^3 := one_le_pow₀ hT
  have hT23 : T^2 ≤ T^3 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hT) (sq_nonneg T)]
  have hT12 : T ≤ T^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hT) hT₀]
  have hT13 : T ≤ T^3 := hT12.trans hT23
  have hST : S+J ≤ (1+J)*T := by dsimp only [T];nlinarith only [mul_nonneg hJ.le hS]
  have hST3 : S+J ≤ (1+J)*T^3 := hST.trans (mul_le_mul_of_nonneg_left hT13 (by positivity))
  have hAge : (1+age)^2 ≤ 4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha₁) (show 0 ≤ age+3 by linarith)]
  have hSrc2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAge (mul_nonneg hA hε)) (pow_nonneg hT₀ 2)
  have hSrc3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAge (mul_nonneg hA hε)) (pow_nonneg hT₀ 3)
  have hCQ : vQ*C*((v.expanding:ℝ)+Y) ≤ Vcoef*b*R :=
    (mul_le_mul_of_nonneg_right hQ (add_nonneg hU₀ hY)).trans
      (mul_le_mul_of_nonneg_left hUR (mul_nonneg hV hb))
  have hFeedback : (S+J)*(2*K*T*b)+J*(Vcoef*b) ≤ δ := by
    have h₁ := mul_le_mul_of_nonneg_right hST (by positivity : 0 ≤ 2*K*T*b)
    have h₂ := mul_le_mul_of_nonneg_left hT2 (by positivity : 0 ≤ J*Vcoef*b)
    have h₃ : 0 ≤ T^2*b := mul_nonneg (sq_nonneg _) hb
    dsimp only [δ,D]
    nlinarith only [h₁,h₂,h₃]
  have hPhaseFeedback : S*(2*K*T*b) ≤ δ := by
    have hST₀ : S ≤ T := by dsimp only [T];linarith
    have h₁ := mul_le_mul_of_nonneg_right hST₀ (by positivity : 0 ≤ 2*K*T*b)
    have h₂ : 0 ≤ (1+2*K*J+J*Vcoef)*T^2*b := by positivity
    dsimp only [δ,D]
    nlinarith only [h₁,h₂]
  have hδ₀ : 0 ≤ δ := mul_nonneg (mul_nonneg hD.le (sq_nonneg _)) hb
  have hSmallR := (mul_le_mul_of_nonneg_right hFeedback hR₀).trans (mul_le_mul_of_nonneg_left hRh hδ₀)
  have hPhaseR := (mul_le_mul_of_nonneg_right hPhaseFeedback hR₀).trans (mul_le_mul_of_nonneg_left hRh hδ₀)
  have hεT : ε ≤ ε*T^3 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hT3 hε
  have hηT := mul_le_mul_of_nonneg_left hST3 (mul_nonneg hKS (sq_nonneg η))
  have hAP : 2+KS*(1+J)+4*A*(1+J) ≤ Cf := by dsimp only [Cf];nlinarith only [hC,hKP,mul_nonneg hKP hJ.le]
  have hPP : 1+KP+4*A ≤ Cf := by dsimp only [Cf];nlinarith only [hC,hKS,mul_nonneg (add_nonneg (add_nonneg hKS hKP) (show 0 ≤ 4*A by positivity)) hJ.le]
  have hPC : C+1 ≤ Cf := by
    have hn : 0 ≤ (KS+KP+4*A)*(1+J) := by positivity
    dsimp only [Cf];linarith only [hn]
  have hJMS := mul_le_mul_of_nonneg_left hMS hJ.le
  have hSMS := mul_le_mul_of_nonneg_left hMS hS
  have hSMP := mul_le_mul_of_nonneg_left hMP hS
  have hJQ := mul_le_mul_of_nonneg_left hCQ hJ.le
  have hJSource := mul_le_mul_of_nonneg_left hSrc2 hJ.le
  have hTSource := mul_le_mul_of_nonneg_left hT23 (by positivity : 0 ≤ 4*A*ε*J)
  have hST3P : S ≤ T^3 := (show S ≤ T by dsimp only [T];linarith).trans hT13
  have hPη := mul_le_mul_of_nonneg_right hST3P (mul_nonneg hKP (sq_nonneg η))
  have hδh := mul_le_mul_of_nonneg_right hδ hh
  have hPhaseShape : S*C*((v.expanding:ℝ)+Y)+h ≤ Cf*T*(h+Y) := by
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add_right hU Y) (mul_nonneg hS hC)
    have h₂ := mul_le_mul_of_nonneg_left (show S ≤ T by dsimp only [T];linarith) (mul_nonneg hC (add_nonneg hh hY))
    have h₃ := mul_le_mul_of_nonneg_right hPC (mul_nonneg hT₀ (add_nonneg hh hY))
    have h₄ := mul_le_mul hT (le_add_of_nonneg_right hY : h ≤ h+Y) hh hT₀
    nlinarith only [h₁,h₂,h₃,h₄]
  have hStable' : (v.stable:ℝ) ≤ v₀+J*(MS+vQ*C*((v.expanding:ℝ)+Y)+(A*ε)*(1+age)^2*T^2) := by
    simpa only [J,one_div,inv_mul_eq_div] using hStable
  have hSourceY : 2*ε+KS*η^2*(S+J)+4*A*ε*(T^3+J*T^2) ≤ Cf*(ε+η^2)*T^3 := by
    have hRaw : 2*ε+KS*η^2*(S+J)+4*A*ε*(T^3+J*T^2) ≤
        (2+4*A*(1+J))*ε*T^3+(KS*(1+J))*η^2*T^3 := by
      linear_combination 2*hεT+hηT+hTSource
    have hKε : 2+4*A*(1+J) ≤ Cf := by nlinarith only [hAP,mul_nonneg hKS (show 0 ≤ 1+J by positivity)]
    have hKη : KS*(1+J) ≤ Cf := by nlinarith only [hAP,mul_nonneg hA (show 0 ≤ 1+J by positivity)]
    have h₁ := mul_le_mul_of_nonneg_right hKε (mul_nonneg hε (pow_nonneg hT₀ 3))
    have h₂ := mul_le_mul_of_nonneg_right hKη (mul_nonneg (sq_nonneg η) (pow_nonneg hT₀ 3))
    linear_combination hRaw+h₁+h₂
  have hSourceP : ε+KP*η^2*S+4*A*ε*T^3 ≤ Cf*(ε+η^2)*T^3 := by
    have hKε : 1+4*A ≤ Cf := by linarith only [hPP,hKP]
    have hKη : KP ≤ Cf := by linarith only [hPP,hA]
    have h₁ := mul_le_mul_of_nonneg_right hKε (mul_nonneg hε (pow_nonneg hT₀ 3))
    have h₂ := mul_le_mul_of_nonneg_right hKη (mul_nonneg (sq_nonneg η) (pow_nonneg hT₀ 3))
    linear_combination hεT+hPη+h₁+h₂
  have hRawY : (v.action:ℝ)+v.stable ≤
      (2*ε+KS*η^2*(S+J)+4*A*ε*(T^3+J*T^2))+
        ((S+J)*(2*K*T*b)+J*(Vcoef*b))*R := by
    linear_combination hAct+hStable'+hIA+hIV+hSrc3+hSMS+hJMS+hJQ+hJSource
  have hRawP : (v.angle:ℝ) ≤ (ε+KP*η^2*S+4*A*ε*T^3)+S*C*((v.expanding:ℝ)+Y)+S*(2*K*T*b)*R := by
    linear_combination hPhase+hIP+hSrc3+hSMP
  refine ⟨?_,?_⟩
  · linear_combination hRawY+hSourceY+hSmallR
  · linear_combination hRawP+hSourceP+hPhaseR+hδh+hPhaseShape

/-- The manuscript's joint unweighted auxiliary supremum. -/
def sourceY (q L κ Λ te S : ℝ) (n : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → WeightedWienerSpace.Space ℤ) : NNReal :=
  weightedNorm (fun _=>0) S (fun s=>
    |(actualDifference q L te n μ Φ s).1.2.2|+|(actualDifference q L te n μ Φ s).1.1|+
      coordinateMaximum q L κ Λ μ n Φ G (time te (tau q L n) s))

/-- The genuine joint Y is attained and equivalent to the stronger sum of
three separate actual suprema; their witnesses are never identified. -/
private theorem sourceY_comparison {q L κ Λ te S T : ℝ} {n : ℕ}
    {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ} {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    {G : Fin n → Fin 4 → Fin 2 → ℝ → WeightedWienerSpace.Space ℤ}
    (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : time te (tau q L n) S ≤ T)
    (hClosed : HierarchyQuietSelectedCommonProjectionsC1.ClosedParameterData q L T n μ Φ)
    (hCoarse : ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc 0 T)) :
    let D := actualDifference q L te n μ Φ
    let v := components q L κ Λ te S n μ Φ G (fun _=>0)
    let Y := sourceY q L κ Λ te S n μ Φ G
    (∃ s ∈ Icc (0:ℝ) S, (Y:ℝ)=|(D s).1.2.2|+|(D s).1.1|+
      coordinateMaximum q L κ Λ μ n Φ G (time te (tau q L n) s)) ∧
    (Y:ℝ) ≤ auxiliary v ∧ (auxiliary v:ℝ) ≤ 3*Y := by
  let D := actualDifference q L te n μ Φ
  let E := fun s=>coordinateMaximum q L κ Λ μ n Φ G (time te (tau q L n) s)
  let J := fun s=>|(D s).1.2.2|+|(D s).1.1|+E s
  let Y := sourceY q L κ Λ te S n μ Φ G
  let v := components q L κ Λ te S n μ Φ G (fun _=>0)
  have hZeroI : IntegrableOn (fun _:ℝ=>(0:ℝ)) (Icc 0 S) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp intervalIntegrable_const
  obtain ⟨hD,hE⟩ := continuous_paths hte hEnd hClosed hCoarse
  have hJC : ContinuousOn J (Icc (0:ℝ) S) := (hD.fst.snd.snd.abs.add hD.fst.fst.abs).add hE
  have hJ₀ (s : ℝ) : 0 ≤ J s := add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (NNReal.coe_nonneg _)
  have hCaps := component_bounds hte hS hEnd hClosed hCoarse hZeroI
  have hCaps0 (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) := hCaps s hs
  simp only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,Real.exp_zero,one_mul] at hCaps0
  have hJoint (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : J s ≤ Y := by
    have h := (norm_le_iff hS hZeroI hJC).mp (le_refl (weightedNorm (fun _=>0) S J:ℝ)) s hs
    simpa only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,Real.exp_zero,
      one_mul,Real.norm_eq_abs,abs_of_nonneg (hJ₀ s),Y,sourceY,J,D,E] using h
  obtain ⟨s,hs,hEq,_⟩ := attained hS hZeroI hJC
  refine ⟨⟨s,hs,?_⟩,?_,?_⟩
  · simpa only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,Real.exp_zero,
      one_mul,Real.norm_eq_abs,abs_of_nonneg (hJ₀ s),Y,sourceY,J,D,E] using hEq
  · apply (norm_le_iff hS hZeroI hJC).2
    intro s hs
    obtain ⟨hA,_,hV,_,_,hE,_⟩ := hCaps0 s hs
    have h := add_le_add (add_le_add hV hA) hE
    simpa only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,Real.exp_zero,
      one_mul,Real.norm_eq_abs,abs_of_nonneg (hJ₀ s),auxiliary,NNReal.coe_add] using h.trans_eq (by ring)
  · have hA : (v.action:ℝ) ≤ Y := by
      apply (norm_le_iff hS hZeroI hD.fst.fst).2
      intro s hs
      have h := hJoint s hs
      have he : 0 ≤ E s := NNReal.coe_nonneg _
      simp only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,
        Real.exp_zero,one_mul,Real.norm_eq_abs]
      change |(D s).1.1| ≤ Y
      dsimp only [J] at h
      linarith only [h,he,abs_nonneg (D s).1.2.2]
    have hV : (v.stable:ℝ) ≤ Y := by
      apply (norm_le_iff hS hZeroI hD.fst.snd.snd).2
      intro s hs
      have h := hJoint s hs
      have he : 0 ≤ E s := NNReal.coe_nonneg _
      simp only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,
        Real.exp_zero,one_mul,Real.norm_eq_abs]
      change |(D s).1.2.2| ≤ Y
      dsimp only [J] at h
      linarith only [h,he,abs_nonneg (D s).1.1]
    have hEc : (v.coarse:ℝ) ≤ Y := by
      apply (norm_le_iff hS hZeroI hE).2
      intro s hs
      have h := hJoint s hs
      have he : 0 ≤ E s := NNReal.coe_nonneg _
      simp only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,
        Real.exp_zero,one_mul,Real.norm_eq_abs]
      change |E s| ≤ Y
      rw [abs_of_nonneg he]
      dsimp only [J] at h
      linarith only [h,abs_nonneg (D s).1.1,abs_nonneg (D s).1.2.2]
    dsimp only [auxiliary,NNReal.coe_add]
    linarith only [hA,hV,hEc]


/-- Actual original unit-weight fine feedback, before adding the coarse and impulse rows. -/
theorem on_original_stopped_charts {q B δ rn CQ K Cgeo Cf Ccentral Cqs Cqp τStar Cy Csh Cph : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/32) (hCQ : 1 ≤ CQ)
    (hK : 16 ≤ K) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf) (hqs : 0 ≤ Cqs) (hqp : 0 ≤ Cqp)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cqs Cqp) (hStar : 0 < τStar)
    (hy : 0 ≤ Cy) (hSh : 0 ≤ Csh) (hPh₀ : 0 ≤ Cph) :
    ∃ Cfine ≥ (1:ℝ), ∃ Dfine > (0:ℝ), ∀ hStar ≥ (0:ℝ), ∀ Csched ≥ (0:ℝ),
    ∀ (m : ℕ), ∀ tol > (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {ε η₀ T te S κ Λ Ccompare Cb Dphase Djet : ℝ} {N n : ℕ} {hq₀ : 1 < q},
    ∀ (degrees : Finset ℕ), QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    n < N → 0 < T → T ≤ 1 → 0 ≤ te → 0 ≤ S → time te (tau q L n) S ≤ T →
    T ≤ Csched*(∑ j ∈ Finset.Icc n N, tau q L j*(1+ell q L j)) →
    te ≤ Csched*(∑ j ∈ Finset.Icc (n+1) N, tau q L j*(1+ell q L j)) →
    ∀ (p : Parameters q L B N) (u : ℝ → VortexState)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT →
    QuietStableData q L (2*CQ) Cb N (QuietHierarchyInitialCarrier.tag eQ p) →
    ∀ (ψ : ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun z => canonicalVelocity (Ω 1 z))
    let Z := TransportedCanonicalReference.reference 1 (Ω 1)
    let τ := tau q L n
    let f := time te τ
    let _H := te/τ+S
    let _Cevt := eventConstant (2*CQ)
    let P := fun h s => actualParameters q L (μ h) n (Φ (Fin.last n) h) (f s)
    let aR := OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
    (∀ (j : Fin (n+1)) (h : Fin 2), PhaseWitnessData q L δ 0 (T/tau q L j) Dphase Djet j N (Ω h) (μ h) (Φ j h)) →
    ActualReceiverCenteredPaths.ChartRows q L T n μ (Φ (Fin.last n)) →
    ActualParameterJetsData q L T n N Ω μ Φ → ClosedParameterData q L T n μ Φ →
    ActualLowerShapeData q L T κ Λ τStar Cy Csh μ n Φ G →
    ActualCoordinateData q L T κ Λ τStar Cy Cph Ccompare μ n Φ G →
    (∀ z ∈ Icc (0:ℝ) T, ∀ j ≤ N, SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ v => Z v+(R L j:Plane)) z ≤ δ*R L j) →
    (∀ z ∈ Icc (0:ℝ) T, ∀ j ≤ n, HierarchySourceCurrentWeightedDefectC1.axes q L j (μ 1) z ∈ SourceQuietChartClosure.sourceBox) →
    (∀ s ∈ Ioo (0:ℝ) S, SourceSupportRadiusContinuity.rawRadius (μ₀ n) F (centers (μ 1 n)) (f s) ≤ d q L n*rn) →
    (∀ s ∈ Ioo (0:ℝ) S, (∑ i : Fin 4,variance (μ 1 n i (f s))) ≤ 8*CQ*(a q L n)^2) →
    (∀ s ∈ Ioo (0:ℝ) S, ‖(positionRatio q L n)⁻¹ • ((P 1 s).2.2-(P 0 s).2.2)‖ ≤ 1) →
    ActivatedCoverage q L δ Cgeo K te (f S) N n (Ω 1) (μ 1) →
    (∀ s ∈ Ioo (0:ℝ) S, PresectionReceiverTail.OutgoingAt q L δ Cgeo K (f s) N n (Ω 1) (μ 1)) →
    ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc 0 T) →
    (∀ s ∈ Icc (0:ℝ) S, |(P 1 s).1.2.1-(P 0 s).1.2.1| ≤ hStar) →
    PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G te ≤ epsilon q L n →
    let v := components q L κ Λ te S n μ Φ G (fun _=>0)
    let Tclock := 1+S
    let Y := sourceY q L κ Λ te S n μ Φ G
    let δfine := deltaFine Dfine q L n S
    IntegralData q L te S n N Ω μ Φ ∧ ContinuousOn aR (Icc 0 S) ∧ IntegrableOn aR (Icc 0 S) ∧
    (∃ s ∈ Icc (0:ℝ) S, (Y:ℝ)=|(actualDifference q L te n μ Φ s).1.2.2|+
      |(actualDifference q L te n μ Φ s).1.1|+coordinateMaximum q L κ Λ μ n Φ G (f s)) ∧
    (Y:ℝ) ≤ auxiliary v ∧ (auxiliary v:ℝ) ≤ 3*Y ∧
    0 ≤ δfine ∧ Tclock^m*δfine ≤ tol ∧
    ((v.action:ℝ)+v.stable ≤ Cfine*(epsilon q L n+(eta q L n)^2)*Tclock^3+
        δfine*(hStar+auxiliary v+v.angle+v.impulse) ∧
      (v.angle:ℝ) ≤ Cfine*Tclock*(hStar+auxiliary v)+
        Cfine*(epsilon q L n+(eta q L n)^2)*Tclock^3+δfine*(auxiliary v+v.angle+v.impulse)) := by
  obtain ⟨A,hA,C,hC,M,hM,hOriginal⟩ := OriginalUnweightedFineRows.on_stopped_charts (Cgeo:=Cgeo) (B:=B)
    hq hδ hδmax hrn hrnmax hCQ hK hf hJac hqs hqp hStatic hStar
  let cpS := 8448*(Cf*‖CenteredChart.axesCLM‖)
  let cpP := 33792*‖CenteredChart.axesCLM‖
  let KS := 16*cpS*CQ
  let KP := 16*cpP*CQ
  let evt := eventConstant (2*CQ)
  let K₁ := coefficientConstant Cqs Csh evt Cy
  let K₂ := coefficientConstant Cqp Cph evt Cy
  let K := 1+K₁+K₂
  let Vcoef := |HierarchySourceStableBoundC1.stableConstant (2*CQ)| *C
  have hEvt : 0 ≤ evt := zero_le_one.trans (le_max_left _ _)
  have hCQ₀ := zero_le_one.trans hCQ
  have hKS : 0 ≤ KS := by dsimp only [KS,cpS];positivity
  have hKP : 0 ≤ KP := by dsimp only [KP,cpP];positivity
  have hC₀ := zero_le_one.trans hC
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁,coefficientConstant];positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂,coefficientConstant];positivity
  have hK₀ : 0 ≤ K := by dsimp only [K];linarith only [hK₁,hK₂]
  have hVcoef : 0 ≤ Vcoef := mul_nonneg (abs_nonneg _) hC₀
  obtain ⟨Cfine,hFine,Dfine,hD,hReduce⟩ := reduce_fine (zero_le_one.trans hA) hC₀ hKS hKP hK₀ hVcoef
  refine ⟨Cfine,hFine,Dfine,hD,?_⟩
  intro hStar hh Csched hSched m tol htol
  have hCs : 0 ≤ Csched+1 := by linarith
  filter_upwards [hOriginal Csched hSched,ReceiverFineFeedbackPayment.scheduled_age hq hSched,
    delta_uniform hq hCs hD htol m,delta_uniform hq hCs hD zero_lt_one 0] with L hOriginalL hSchedule hPay hSmall
  intro ε η₀ T te S κ Λ Ccompare Cb Dphase Djet N n hq₀ degrees hNum hn hT₀ hT hte hS hEnd hSchedT hSchedE
    p u eQ eT hQ hTag hMatch hStable ψ Φ G
  dsimp only
  intro hPh hRows hJets hClosed hLower hActual hMacro hBox hCore hVar hXi hCover hAdj hCoarse hUstop hEntry
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let τ := tau q L n
  let v := components q L κ Λ te S n μ Φ G (fun _=>0)
  let Y := auxiliary v
  let α := positionRatio q L n
  let Ac := τ*h L^beta q
  let H := te/τ+S
  let Tc := 1+S
  let b := ReferenceBox.width q L n+α^2
  let Fcap := (v.expanding:ℝ)+Y+v.angle+α*v.impulse
  let MS := feedbackPrice Cqs Csh cpS CQ α Ac (eta q L n) evt Cy H 1 v.impulse Fcap Y
  let MP := feedbackPrice Cqp Cph cpP CQ α Ac (eta q L n) evt Cy H 1 v.impulse Fcap Y
  let vQ := |HierarchySourceStableBoundC1.stableConstant (2*CQ)| *ReferenceBox.width q L n
  obtain ⟨haC,haI,hBounds,hIntegral,hUpper,hPoint,hMaxRows⟩ := hOriginalL degrees hNum hn hT₀ hT hte hS hEnd hSchedT
    p u eQ eT hQ hTag hMatch hStable ψ Φ G hPh hRows hJets hClosed hLower hActual hMacro hBox hCore hVar hXi hCover hAdj hSh hPh₀ hy hCoarse
  obtain ⟨hAge₁,hH₁⟩ := hSchedule n N hn.le te S T hte hS hEnd hSchedT hSchedE
  have hAge₀ := div_nonneg hte (tau_pos q L n).le
  have hSEnd : S ≤ (Csched+1)*(1+ell q L n) := (le_add_of_nonneg_left hAge₀).trans hH₁
  have hδsmall : deltaFine Dfine q L n S ≤ 1 := by simpa only [pow_zero,one_mul] using hSmall n S hS hSEnd
  have hδpay := hPay n S hS hSEnd
  have hτ := tau_pos q L n
  have hα := (positionRatio_pos q L n).le
  have hα₁ : α ≤ 1 := (positionRatio_le_one_eighth hq hNum.1 n).trans (by norm_num)
  have hAc : 0 ≤ Ac := mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)
  have hAcW : Ac ≤ ReferenceBox.width q L n := le_add_of_nonneg_right (sq_nonneg _)
  have hH : 0 ≤ H := add_nonneg hAge₀ hS
  have hb : 0 ≤ b := add_nonneg (hAc.trans hAcW) (sq_nonneg _)
  have hTc : 1 ≤ Tc := by dsimp only [Tc];linarith
  have hAgeClock : 1+H ≤ 2*Tc := by dsimp only [H,Tc];linarith only [hAge₁,hS]
  have hCoefficient {cq cl : ℝ} (hcq : 0 ≤ cq) (hcl : 0 ≤ cl)
      (hκ : coefficientConstant cq cl evt Cy ≤ K) : coefficient cq cl evt Cy α Ac H ≤ 2*K*Tc*b := by
    have h := coefficient_bound hcq hcl hEvt hy hα hα₁ hAc hAcW hH
    have h₁ := mul_le_mul_of_nonneg_right hκ (mul_nonneg (show 0 ≤ 1+H by linarith) hb)
    have h₂ := mul_le_mul_of_nonneg_left hAgeClock (mul_nonneg hK₀ hb)
    nlinarith only [h,h₁,h₂]
  have hCS := hCoefficient hqs hSh (show K₁ ≤ K by dsimp only [K];linarith only [hK₂])
  have hCP := hCoefficient hqp hPh₀ (show K₂ ≤ K by dsimp only [K];linarith only [hK₁])
  have hTotal : 0 ≤ ReceiverFineFeedbackPayment.total v := by
    dsimp only [ReceiverFineFeedbackPayment.total,errors];positivity
  have hMS : MS ≤ 2*K*Tc*b*ReceiverFineFeedbackPayment.total v+KS*(eta q L n)^2 :=
    (unit_price hqs hSh hEvt hy hα hα₁ hAc hH v).trans
      (add_le_add (mul_le_mul_of_nonneg_right hCS hTotal) le_rfl)
  have hMP : MP ≤ 2*K*Tc*b*ReceiverFineFeedbackPayment.total v+KP*(eta q L n)^2 :=
    (unit_price hqp hPh₀ hEvt hy hα hα₁ hAc hH v).trans
      (add_le_add (mul_le_mul_of_nonneg_right hCP hTotal) le_rfl)
  have hVQ : vQ*C ≤ Vcoef*b := by
    have h := mul_le_mul_of_nonneg_left (show ReferenceBox.width q L n ≤ b from le_add_of_nonneg_right (sq_nonneg α)) hVcoef
    dsimp only [Vcoef,vQ,b] at *
    nlinarith only [h]
  have hZeroI : IntegrableOn (fun _:ℝ=>(0:ℝ)) (Icc 0 S) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp intervalIntegrable_const
  obtain ⟨hPath,_⟩ := continuous_paths hte hEnd hClosed hCoarse
  have hUmax : (v.expanding:ℝ) ≤ hStar := by
    apply (norm_le_iff hS hZeroI hPath.fst.snd.fst).2
    intro s hs
    simpa only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,Real.exp_zero,
      one_mul,Real.norm_eq_abs,actualDifference,Prod.fst_sub,Prod.snd_sub] using hUstop s hs
  obtain ⟨hA₀,_,hV₀,hP₀,_,_⟩ := ReceiverFineFeedbackPayment.entry_components q L κ Λ te n μ Φ G
  have hSolved := hReduce v (epsilon_pos (L_pos_of_log_eight_le hNum.1) q n).le hAge₀ hAge₁ hS hh hb
    hUmax (hA₀.trans hEntry) (hV₀.trans hEntry) (hP₀.trans hEntry) hVQ hMS hMP hδsmall
    hMaxRows.1 hMaxRows.2.1 hMaxRows.2.2
  obtain ⟨hAttained,hYlo,hYhi⟩ := sourceY_comparison hte hS hEnd hClosed hCoarse
  have hδ₀ : 0 ≤ deltaFine Dfine q L n S := mul_nonneg (mul_nonneg hD.le (sq_nonneg _)) hb
  exact ⟨hIntegral,haC,haI,hAttained,hYlo,hYhi,hδ₀,hδpay,hSolved⟩

end EulerLean.Patch.OriginalUnweightedFineFeedback
