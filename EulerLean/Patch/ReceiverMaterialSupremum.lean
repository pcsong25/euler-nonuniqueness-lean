import EulerLean.Patch.ReceiverFineWeightedIntegral
import EulerLean.Patch.SelectedPresectionOriginalRows

/-! Proposition 5.6, printed p. 55. The common-interval suprema for the
material comparison and the sum of the four separate auxiliary norms. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverMaterialSupremum
open Set Filter MeasureTheory Euler Vortex FullChartSmooth Scales
open CurrentWeightedDifferenceIntegral
open ReceiverFineWeightedIntegral HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonProjectionsC1
open HierarchyQuietSelectedCommonLowerJetsC1 SourceNormalizationJetsC1 WeightedWienerSpace

/-- The manuscript's weighted supremum, including the initial time. -/
def weightedNorm {E : Type*} [SeminormedAddCommGroup E] (a : ℝ → ℝ) (S : ℝ) (x : ℝ → E) : NNReal :=
  Real.toNNReal (sSup ((fun t => CurrentWeightedDifferenceIntegral.weight a t*‖x t‖) '' Icc 0 S))

/-- The supremum is attained, also on the single-point stopped interval. -/
theorem attained {E : Type*} [SeminormedAddCommGroup E] {a : ℝ → ℝ} {S : ℝ} {x : ℝ → E}
    (hS : 0 ≤ S) (ha : IntegrableOn a (Icc 0 S)) (hx : ContinuousOn x (Icc 0 S)) :
    ∃ t ∈ Icc (0:ℝ) S, (weightedNorm a S x : ℝ)=CurrentWeightedDifferenceIntegral.weight a t*‖x t‖ ∧
      ∀ s ∈ Icc (0:ℝ) S, CurrentWeightedDifferenceIntegral.weight a s*‖x s‖ ≤ weightedNorm a S x := by
  have haI := (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr ha
  have hwAC : AbsolutelyContinuousOnInterval (CurrentWeightedDifferenceIntegral.weight a) 0 S :=
    IntegratedGronwall.absolutelyContinuous_exp (haI.absolutelyContinuousOnInterval_intervalIntegral (c:=0) (by simp)).neg
  have hw := hwAC.continuousOn.mono Icc_subset_uIcc
  obtain ⟨t,ht,he,hm⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge (nonempty_Icc.mpr hS) (hw.mul hx.norm)
  change sSup ((fun s => CurrentWeightedDifferenceIntegral.weight a s*‖x s‖) '' Icc 0 S)=_ at he
  have heq : (weightedNorm a S x : ℝ)=CurrentWeightedDifferenceIntegral.weight a t*‖x t‖ := by
    rw [weightedNorm,he]
    exact Real.coe_toNNReal _ (mul_nonneg (show 0 ≤ CurrentWeightedDifferenceIntegral.weight a t from (Real.exp_pos _).le) (norm_nonneg _))
  exact ⟨t,ht,heq,fun s hs=>(hm s hs).trans_eq heq.symm⟩

/-- Use the actual maximum to pass between a closed-prefix estimate and a
single scalar inequality on the current stopped interval. -/
theorem norm_le_iff {E : Type*} [SeminormedAddCommGroup E] {a : ℝ → ℝ} {S b : ℝ} {x : ℝ → E}
    (hS : 0 ≤ S) (ha : IntegrableOn a (Icc 0 S)) (hx : ContinuousOn x (Icc 0 S)) :
    (weightedNorm a S x : ℝ) ≤ b ↔ ∀ s ∈ Icc (0:ℝ) S, CurrentWeightedDifferenceIntegral.weight a s*‖x s‖ ≤ b := by
  obtain ⟨t,ht,he,hm⟩ := attained hS ha hx
  exact ⟨fun h s hs=>(hm s hs).trans h,fun h=>he.trans_le (h t ht)⟩

/-- Component magnitudes of the two material charts on one interval. -/
structure Components where
  action : NNReal
  expanding : NNReal
  stable : NNReal
  angle : NNReal
  impulse : NNReal
  coarse : NNReal

/-- Compute all six suprema on the same physical prefixes. The impulse
is the difference of offsets divided by the position ratio. -/
def components (q L κ Λ te S : ℝ) (n : ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (a : ℝ → ℝ) : Components :=
  let D := actualDifference q L te n μ Φ
  ⟨weightedNorm a S (fun s => (D s).1.1),weightedNorm a S (fun s => (D s).1.2.1),
    weightedNorm a S (fun s => (D s).1.2.2),weightedNorm a S (fun s => (D s).2.1),
    weightedNorm a S (fun s => (positionRatio q L n)⁻¹ • (D s).2.2),
    weightedNorm a S (fun s => coordinateMaximum q L κ Λ μ n Φ G (SourceNormalizationJetsC1.time te (tau q L n) s))⟩

/-- The product chart is controlled by the four scalar components and the unscaled offset. -/
def Components.chart (v : Components) (α : ℝ) : NNReal :=
  v.action+v.expanding+v.stable+v.angle+α.toNNReal*v.impulse

/-- The three errors in the order expanding, angular, auxiliary of p. 55. -/
def errors (ε : ℝ) (v : Components) : ℝ × ℝ × ℝ :=
  (ε⁻¹*v.expanding,v.angle,(v.stable:ℝ)+v.action+v.impulse+v.coarse)

/-- All actual component paths are continuous up to both ends of the
stopped prefix, including the finite maximum when there are no coarser indices. -/
theorem continuous_paths {q L κ Λ te S T : ℝ} {n : ℕ}
    {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ} {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    {G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ} (hte : 0 ≤ te)
    (hEnd : time te (tau q L n) S ≤ T) (hClosed : ClosedParameterData q L T n μ Φ)
    (hCoarse : ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc 0 T)) :
    ContinuousOn (actualDifference q L te n μ Φ) (Icc 0 S) ∧
    ContinuousOn (fun s => coordinateMaximum q L κ Λ μ n Φ G (time te (tau q L n) s)) (Icc 0 S) := by
  have hτ := (tau_pos q L n).le
  have hMap : MapsTo (time te (tau q L n)) (Icc 0 S) (Icc 0 T) :=
    fun _ hs=>⟨add_nonneg hte (mul_nonneg hτ hs.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ)).trans hEnd⟩
  have hf : Continuous (time te (tau q L n)) := by unfold time; fun_prop
  have hP (h : Fin 2) := (((hClosed (Fin.last n)).1 h).2).comp hf.continuousOn hMap
  exact ⟨(hP 1).sub (hP 0),hCoarse.comp hf.continuousOn hMap⟩

private theorem chart_norm_le (x : Parameters) {α : ℝ} (hα : 0 < α) :
    ‖x‖ ≤ |x.1.1|+|x.1.2.1|+|x.1.2.2|+|x.2.1|+α*‖α⁻¹ • x.2.2‖ := by
  have hScale : α*‖α⁻¹ • x.2.2‖=‖x.2.2‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hα.le),←mul_assoc,mul_inv_cancel₀ hα.ne',one_mul]
  rw [hScale]
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  have hA := abs_nonneg x.1.1
  have hU := abs_nonneg x.1.2.1
  have hV := abs_nonneg x.1.2.2
  have hP := abs_nonneg x.2.1
  have hX := norm_nonneg x.2.2
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> linarith only [hA,hU,hV,hP,hX]

/-- The actual supremum bounds each component and the full material
chart. The full chart retains the position ratio multiplying the scaled impulse. -/
theorem component_bounds {q L κ Λ te S T : ℝ} {n : ℕ} {a : ℝ → ℝ}
    {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ} {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    {G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ} (hte : 0 ≤ te) (hS : 0 ≤ S)
    (hEnd : time te (tau q L n) S ≤ T) (hClosed : ClosedParameterData q L T n μ Φ)
    (hCoarse : ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc 0 T))
    (ha : IntegrableOn a (Icc 0 S)) :
    let D := actualDifference q L te n μ Φ
    let v := components q L κ Λ te S n μ Φ G a
    ∀ s ∈ Icc (0:ℝ) S, let w := CurrentWeightedDifferenceIntegral.weight a s
      w*|(D s).1.1| ≤ v.action ∧ w*|(D s).1.2.1| ≤ v.expanding ∧
      w*|(D s).1.2.2| ≤ v.stable ∧ w*|(D s).2.1| ≤ v.angle ∧
      w*‖(positionRatio q L n)⁻¹ • (D s).2.2‖ ≤ v.impulse ∧
      w*coordinateMaximum q L κ Λ μ n Φ G (time te (tau q L n) s) ≤ v.coarse ∧
      w*‖D s‖ ≤ (v.action:ℝ)+v.expanding+v.stable+v.angle+positionRatio q L n*v.impulse := by
  obtain ⟨hD,hE⟩ := continuous_paths hte hEnd hClosed hCoarse
  let D := actualDifference q L te n μ Φ
  let α := positionRatio q L n
  have hα : 0 < α := positionRatio_pos q L n
  have hXi : ContinuousOn (fun s => α⁻¹ • (D s).2.2) (Icc 0 S) := (continuousOn_const (c:=α⁻¹)).smul hD.snd.snd
  dsimp only
  intro s hs
  have bound {E : Type} [SeminormedAddCommGroup E] {x : ℝ → E} (hx : ContinuousOn x (Icc 0 S)) :=
    (norm_le_iff hS ha hx).mp le_rfl s hs
  have hA := bound hD.fst.fst
  have hU := bound hD.fst.snd.fst
  have hV := bound hD.fst.snd.snd
  have hP := bound hD.snd.fst
  simp only [Real.norm_eq_abs] at hA hU hV hP
  have hX := bound hXi
  have hC := bound hE
  have hC0 : 0 ≤ coordinateMaximum q L κ Λ μ n Φ G (time te (tau q L n) s) := NNReal.coe_nonneg _
  simp only [Real.norm_eq_abs,abs_of_nonneg hC0] at hC
  refine ⟨hA,hU,hV,hP,hX,hC,?_⟩
  have hw : 0 ≤ CurrentWeightedDifferenceIntegral.weight a s := (Real.exp_pos _).le
  have hF := mul_le_mul_of_nonneg_left (chart_norm_le (D s) hα) hw
  have hTotal := add_le_add (add_le_add (add_le_add (add_le_add hA hU) hV) hP)
    (mul_le_mul_of_nonneg_left hX hα.le)
  exact hF.trans ((by ring : _ = CurrentWeightedDifferenceIntegral.weight a s*|(D s).1.1|+
    CurrentWeightedDifferenceIntegral.weight a s*|(D s).1.2.1|+CurrentWeightedDifferenceIntegral.weight a s*|(D s).1.2.2|+
    CurrentWeightedDifferenceIntegral.weight a s*|(D s).2.1|+α*(CurrentWeightedDifferenceIntegral.weight a s*‖α⁻¹ • (D s).2.2‖)).le.trans hTotal)

end EulerLean.Patch.ReceiverMaterialSupremum
