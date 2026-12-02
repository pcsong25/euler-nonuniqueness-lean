import EulerLean.Patch.ReceiverAuxiliaryFeedbackPayment

/-! Printed pp. 55–57. Combine the separate fine, impulse and coarser
weighted rows. The resulting material norm is the one used in (5.22). -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverMaterialAuxiliaryAbsorption
open Set Filter MeasureTheory Euler Vortex Scales ReceiverMaterialSupremum
open ReceiverFineFeedbackPayment ReceiverFineWeightedIntegral
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonProjectionsC1 WeightedWienerSpace
open SourceNormalizationJetsC1

/-- Coupling the separately priced rows yields (5.24) at the level of
the manuscript's actual component norms. The phase row retains its
order-one dependence on the shape. -/
theorem combine {Cf Ci Cc : ℝ} (hf : 0 ≤ Cf) (hi : 0 ≤ Ci) (hc : 0 ≤ Cc) :
    ∃ d > (0:ℝ), ∃ B ≥ (1:ℝ), ∀ v : Components, ∀ {ε η : ℝ}, 0 < ε →
    let e := ε+η^2
    (v.action:ℝ)+v.stable ≤ Cf*e+d*total v →
    (v.angle:ℝ) ≤ Cf*(e+((v.action:ℝ)+v.expanding+v.stable))+d*total v →
    (v.impulse:ℝ) ≤ Ci*e+d*total v → (v.coarse:ℝ) ≤ Cc*e+d*total v →
    (errors ε v).2.2 ≤ B*e*(1+(errors ε v).1) ∧ (errors ε v).2.1 ≤ B*e*(1+(errors ε v).1) := by
  let K := 4+Cf+Ci+Cc
  have hK : 1 ≤ K := by dsimp only [K]; linarith
  obtain ⟨δ₀,hδ₀,hPay⟩ := ReceiverTriangularAbsorption.fixed_weighted_threshold hK
  let δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ zero_lt_one
  let d := δ/4
  have hd : 0 < d := div_pos hδ (by norm_num)
  have hd₁ : d ≤ 1 := by dsimp only [d]; linarith only [show δ ≤ 1 from min_le_right _ _]
  let B := 8*(K+1)^2
  have hB : 1 ≤ B := by dsimp only [B]; nlinarith only [hK,sq_nonneg K]
  refine ⟨d,hd,B,hB,?_⟩
  intro v ε η hε
  dsimp only
  intro hF hPhase hXi hCoarse
  let e := ε+η^2
  let U := (errors ε v).1
  let A := (errors ε v).2.2
  let P := (v.angle:ℝ)
  have hEq : ε*U=(v.expanding:ℝ) := by dsimp only [U,errors]; rw [←mul_assoc,mul_inv_cancel₀ hε.ne',one_mul]
  have hU : 0 ≤ U := mul_nonneg (inv_nonneg.mpr hε.le) v.expanding.coe_nonneg
  have hA : 0 ≤ A := by dsimp only [A,errors]; positivity
  have hP : 0 ≤ P := v.angle.coe_nonneg
  have he : 0 ≤ e := add_nonneg hε.le (sq_nonneg _)
  have hεe : ε ≤ e := le_add_of_nonneg_right (sq_nonneg _)
  have ht : total v=ε*U+A+P := by rw [hEq]; rfl
  have hSmall := hPay δ ⟨hδ.le,min_le_left _ _⟩
  have hTotal := add_nonneg (add_nonneg (mul_nonneg hε.le hU) hA) hP
  have hThree : 3*d ≤ K*δ := by
    have h := le_mul_of_one_le_left hδ.le hK
    dsimp only [d]; linarith only [h,hδ]
  have hFcost : Cf+Ci+Cc ≤ K := by dsimp only [K]; linarith
  have hAux : A ≤ K*e+K*δ*(ε*U+A+P) := by
    rw [ht] at hF hXi hCoarse
    change (v.stable:ℝ)+v.action+v.impulse+v.coarse ≤ _
    dsimp only [e]
    linarith only [hF,hXi,hCoarse,mul_le_mul_of_nonneg_right hFcost he,mul_le_mul_of_nonneg_right hThree hTotal]
  have hShape : (v.action:ℝ)+v.expanding+v.stable ≤ ε*U+A := by
    rw [hEq]; dsimp only [A,errors]
    linarith only [v.impulse.coe_nonneg,v.coarse.coe_nonneg]
  have hp : P ≤ K*(e+ε*U+A)+K*δ*P := by
    rw [ht] at hPhase
    have hBase : Cf*(e+((v.action:ℝ)+v.expanding+v.stable)) ≤ Cf*(e+ε*U+A) := by
      apply mul_le_mul_of_nonneg_left _ hf
      linarith only [hShape]
    have hPos := add_nonneg (mul_nonneg hε.le hU) hA
    have hSelf := mul_le_mul_of_nonneg_right (by linarith only [hThree,hd] : d ≤ K*δ) hP
    have hD := mul_le_of_le_one_left hPos hd₁
    have hCf : Cf+1 ≤ K := by dsimp only [K]; linarith only [hi,hc]
    have hF := mul_le_mul_of_nonneg_right hCf (add_nonneg (add_nonneg he (mul_nonneg hε.le hU)) hA)
    dsimp only [e,P] at *
    nlinarith only [hPhase,hBase,hD,hSelf,hF,he]
  exact ReceiverTriangularAbsorption.weighted_rows hK hδ.le he hε.le hεe hU hA hP hSmall hAux hp

/-- The comparison bounds in (5.24) also control the full weighted
chart and the unweighted unit impulse guard used in the expanding row.
The latter extends from the open stop to the closed endpoints. -/
theorem material_bounds {q L κ Λ te S T ε η B : ℝ} {n : ℕ} {a : ℝ → ℝ}
    {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ} {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    {G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hε : 0 < ε) (hte : 0 ≤ te) (hS : 0 ≤ S)
    (hEnd : time te (tau q L n) S ≤ T) (hClosed : ClosedParameterData q L T n μ Φ)
    (hCoarse : ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc 0 T))
    (ha : IntegrableOn a (Icc 0 S)) :
    let D := actualDifference q L te n μ Φ
    let v := components q L κ Λ te S n μ Φ G a
    let eU := (ε+η^2)*(1+(errors ε v).1)
    (errors ε v).2.2 ≤ B*eU → (errors ε v).2.1 ≤ B*eU →
    ‖(positionRatio q L n)⁻¹ • (D 0).2.2‖ ≤ 1 →
    (∀ s ∈ Ioo (0:ℝ) S, ‖(positionRatio q L n)⁻¹ • (D s).2.2‖ ≤ 1) →
    ∀ s ∈ Icc (0:ℝ) S, let w := CurrentWeightedDifferenceIntegral.weight a s
      let x := ‖(positionRatio q L n)⁻¹ • (D s).2.2‖
      let E := coordinateMaximum q L κ Λ μ n Φ G (time te (tau q L n) s)
      x ≤ 1 ∧ w*(‖D s‖+E) ≤ (1+2*B)*eU ∧ w*x ≤ B*eU ∧
        w*(|(D s).1.2.2|+|(D s).1.1|+|(D s).2.1|+x+E) ≤ 2*B*eU := by
  let D := actualDifference q L te n μ Φ
  let v := components q L κ Λ te S n μ Φ G a
  let e := ε+η^2
  let U := (errors ε v).1
  let eU := e*(1+U)
  dsimp only
  intro hAux hAngle hZero hStop s hs
  have hD := (continuous_paths hte hEnd hClosed hCoarse).1
  have hXC : ContinuousOn (fun s => ‖(positionRatio q L n)⁻¹ • (D s).2.2‖) (Icc 0 S) :=
    ((continuousOn_const (c:=(positionRatio q L n)⁻¹)).smul hD.snd.snd).norm
  have hx : ‖(positionRatio q L n)⁻¹ • (D s).2.2‖ ≤ 1 := by
    rcases hS.eq_or_lt with hz | hpos
    · have hs₀ : s=0 := le_antisymm (hs.2.trans hz.ge) hs.1
      simpa only [hs₀] using hZero
    exact le_on_closure hStop (by simpa only [closure_Ioo hpos.ne] using hXC) continuousOn_const
      (by simpa only [closure_Ioo hpos.ne] using hs)
  have hC := component_bounds hte hS hEnd hClosed hCoarse ha s hs
  obtain ⟨hA,hU,hV,hP,hX,hE,hF⟩ := hC
  have hXi : (v.impulse:ℝ) ≤ (errors ε v).2.2 := by
    dsimp only [errors]
    linarith only [v.stable.coe_nonneg,v.action.coe_nonneg,v.coarse.coe_nonneg]
  have hScaled := mul_le_of_le_one_left v.impulse.coe_nonneg ((positionRatio_le_one_eighth hq hL n).trans (by norm_num))
  have hEU : (v.expanding:ℝ) ≤ eU := by
    have hp : 0 ≤ U := mul_nonneg (inv_nonneg.mpr hε.le) v.expanding.coe_nonneg
    have he : 0 ≤ e := add_nonneg hε.le (sq_nonneg _)
    have h := mul_le_mul_of_nonneg_right (show ε ≤ e from le_add_of_nonneg_right (sq_nonneg _)) hp
    have hEq : ε*U=(v.expanding:ℝ) := by dsimp only [U,errors]; rw [←mul_assoc,mul_inv_cancel₀ hε.ne',one_mul]
    dsimp only [eU]
    linarith only [hEq,h,he]
  change (v.stable:ℝ)+v.action+v.impulse+v.coarse ≤ B*eU at hAux
  change (v.angle:ℝ) ≤ B*eU at hAngle
  refine ⟨hx,?_,hX.trans (hXi.trans hAux),?_⟩
  · rw [mul_add]; nlinarith only [hF,hE,hEU,hAux,hAngle,hScaled]
  · nlinarith only [hV,hA,hP,hX,hE,hAux,hAngle]

end EulerLean.Patch.ReceiverMaterialAuxiliaryAbsorption
