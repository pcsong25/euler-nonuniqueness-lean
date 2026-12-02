import EulerLean.Patch.ReceiverFineResidualPrice

/-! The short preliminary comparison on printed p. 55 only needs a
Lipschitz price for the internal and lower terms. Use the quadratic
offset estimate on the original chart and keep the two actual upper
terms separate. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PresectionFineSpatialResidual
open Set Filter MeasureTheory Euler Vortex Scales FullChartSmooth ConfigurationField
open CorrectedEnergyStatic HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCoarseComparisonC1
open SelectedFineTriangularWeightedRemainderHelper SelectedFinePhaseComparisonHelper
open ReceiverFineResidualPrice SourceQuadraticOffsetDifference WeightedWienerSpace

private def factor (Cq Cl Cy Cp Cv : ℝ) : ℝ :=
  1+Cq+Cl*(32+135168*(5+4*Cy))+16*Cp*Cv

private theorem four {E : Type*} [SeminormedAddCommGroup E] {x y z p : E}
    {Cq Cl Cy Cp Cv F D A η V Q : ℝ} (hq : 0 ≤ Cq) (hl : 0 ≤ Cl)
    (hy : 0 ≤ Cy) (hp : 0 ≤ Cp) (hv : 0 ≤ Cv) (hF : 0 ≤ F) (hD : 0 ≤ D)
    (hA : A ≤ 1) (hV : V ≤ 16*Cv) (hQ : Q ≤ F)
    (hx : ‖x‖ ≤ Cq*Q) (hLower : ‖y‖ ≤ Cl*(32*A*F+135168*A*(5+4*Cy)*D))
    (hPatch : ‖p‖ ≤ Cp*η^2*V) :
    ‖x+y+z+p‖ ≤ factor Cq Cl Cy Cp Cv*(F+D+η^2)+‖z‖ := by
  have hxf := hx.trans (mul_le_mul_of_nonneg_left hQ hq)
  have hAF := mul_le_of_le_one_left hF hA
  have hAD := mul_le_of_le_one_left hD hA
  have hY : ‖y‖ ≤ Cl*(32*F+135168*(5+4*Cy)*D) := by
    apply hLower.trans (mul_le_mul_of_nonneg_left _ hl)
    nlinarith only [hAF,mul_le_mul_of_nonneg_left hAD (by positivity : (0:ℝ) ≤ 135168*(5+4*Cy))]
  have hP := hPatch.trans (mul_le_mul_of_nonneg_left hV (mul_nonneg hp (sq_nonneg η)))
  have hSum := (norm_add_le (x+y+z) p).trans (add_le_add
    ((norm_add_le (x+y) z).trans (add_le_add (norm_add_le x y) le_rfl)) le_rfl)
  let T := F+D+η^2
  have hfT : F ≤ T := by dsimp only [T]; linarith only [hD,sq_nonneg η]
  have hdT : D ≤ T := by dsimp only [T]; linarith only [hF,sq_nonneg η]
  have heT : η^2 ≤ T := by dsimp only [T]; linarith only [hF,hD]
  have ht0 : 0 ≤ T := hF.trans hfT
  dsimp only [factor]
  change ‖x+y+z+p‖ ≤ (1+Cq+Cl*(32+135168*(5+4*Cy))+16*Cp*Cv)*T+‖z‖
  nlinarith only [hSum,hxf,hY,hP,ht0,mul_le_mul_of_nonneg_left hfT hq,
    mul_le_mul_of_nonneg_left hfT (by positivity : 0 ≤ 32*Cl),
    mul_le_mul_of_nonneg_left hdT (by positivity : 0 ≤ 135168*Cl*(5+4*Cy)),
    mul_le_mul_of_nonneg_left heT (by positivity : 0 ≤ 16*Cp*Cv)]

/-- Bound both actual four-term spatial residuals on the short clock,
with the two physical upper projections at the original configurations.
The bound uses the physical variance caps and the static offset
comparison on the stopped chart. -/
theorem exists_bound {Cf Ccentral Cs Cqs Cph Cqp Cy Cv : ℝ} (hf : 0 ≤ Cf)
    (hs : 0 ≤ Cs) (hqs : 0 ≤ Cqs) (hph : 0 ≤ Cph) (hqp : 0 ≤ Cqp)
    (hy : 0 ≤ Cy) (hv : 0 ≤ Cv) (hStatic : CoarseInternalQuadraticCapability Ccentral Cqs Cqp) :
    ∃ C ≥ (1:ℝ), ∀ {q L κ Λ t Cevt : ℝ} {n N : ℕ},
    3 ≤ q → 0 ≤ L → ∀ (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
      (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
    let p := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) t
    (∀ h, (p h).1 ∈ smallSaddleBox ∧ ‖(p h).2.2‖ ≤ 1/16) →
    (∀ h, (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*Cv*(a q L n)^2) →
    FineWeightedRemainderData Cf Cqs Cs Cevt Cy q L κ Λ t n N Ω μ Φ G →
    FinePhaseRemainderData Cqp Cph Cevt Cy q L κ Λ t n N Ω μ Φ G →
    let R := shapeTerms q L t n N Ω μ Φ
    let P := phaseTerms q L t n N Ω μ Φ
    ‖R.1‖+|P.1| ≤ C*(‖p 1-p 0‖+coordinateMaximum q L κ Λ μ n Φ G t+(eta q L n)^2)+‖R.2‖+|P.2| := by
  let Ks := 8448*(Cf*‖CenteredChart.axesCLM‖)
  let Kp := 33792*‖CenteredChart.axesCLM‖
  let A := factor Cqs Cs Cy Ks Cv
  let B := factor Cqp Cph Cy Kp Cv
  have hKs : 0 ≤ Ks := by dsimp only [Ks]; positivity
  have hKp : 0 ≤ Kp := by dsimp only [Kp]; positivity
  refine ⟨A+B,?_,?_⟩
  · dsimp only [A,B,factor]
    linarith only [hqs,hqp,mul_nonneg hs (show 0 ≤ 32+135168*(5+4*Cy) by positivity),
      mul_nonneg hph (show 0 ≤ 32+135168*(5+4*Cy) by positivity),
      show 0 ≤ 16*Ks*Cv by positivity,show 0 ≤ 16*Kp*Cv by positivity]
  intro q L κ Λ t Cevt n N hq hL Ω μ Φ G
  dsimp only
  let p := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let F := ‖p 1-p 0‖
  let D := coordinateMaximum q L κ Λ μ n Φ G t
  let η := eta q L n
  let V := HierarchyNthSourceGradientClock.varianceFactor q L n (fun i => μ 0 n i t) (fun i => μ 1 n i t)
  intro hBox hVar hS hP
  have hQ := (hStatic (p 1) (p 0) 0 (hBox 1).1 (hBox 0).1 (hBox 1).2 (hBox 0).2 le_rfl).2.2.2.1
  have hQF := hQ.trans (mul_le_of_le_one_left (norm_nonneg (p 1-p 0)) (by norm_num))
  have hD : 0 ≤ D := by dsimp only [D,coordinateMaximum]; positivity
  have hV : V ≤ 16*Cv := by
    dsimp only [V,HierarchyNthSourceGradientClock.varianceFactor]
    apply (div_le_iff₀ (sq_pos_of_pos (a_pos q L n))).mpr
    nlinarith only [hVar 0,hVar 1]
  have hτ : tau q L n ≤ 1 := by
    rw [tau_eq_exp,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL)
      (add_nonneg (delta_pos hq).le (mul_nonneg (alpha_pos hq).le (sq_nonneg _)))
  have hh : (h L)^beta q ≤ 1 := Real.rpow_le_one (h_pos L).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL)) (beta_pos hq).le
  have hA := mul_le_one₀ hτ (Real.rpow_nonneg (h_pos L).le (beta q)) hh
  let R := shapeTerms q L t n N Ω μ Φ
  let P := phaseTerms q L t n N Ω μ Φ
  have hsb : ‖R.1‖ ≤ A*(F+D+η^2)+‖R.2‖ :=
    four hqs hs hy hKs hv (norm_nonneg _) hD hA hV hQF hS.1 hS.2.2.1 hS.2.2.2.1
  have hpb : |P.1| ≤ B*(F+D+η^2)+|P.2| :=
    four (E:=ℝ) (η:=η) hqp hph hy hKp hv (norm_nonneg _) hD hA hV hQF hP.1 hP.2.2.1 hP.2.2.2.1
  change ‖R.1‖+|P.1| ≤ (A+B)*(F+D+η^2)+‖R.2‖+|P.2|
  linarith only [hsb,hpb]

end EulerLean.Patch.PresectionFineSpatialResidual
