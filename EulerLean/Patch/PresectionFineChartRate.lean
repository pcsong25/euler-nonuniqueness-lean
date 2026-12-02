import EulerLean.Patch.ReceiverFineResidualPrice
import EulerLean.Foundation.InteriorRightSlopeIntegral

/-! Printed pp. 53–55. On the short interval the fine chart comparison
uses the true unweighted rates. Its offset component is the position
ratio times the separately controlled scaled impulse. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PresectionFineChartRate
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CanonicalSpatialRescaling CorrectedEnergyStatic
open HierarchyQuietSelectedLowerCoordinateC1
open SelectedFineTriangularComparisonHelper SelectedFinePhaseComparisonHelper ReceiverFineResidualPrice
open scoped Topology

private theorem phase_columns {p q : Vortex.SourcePhaseRateDifference.Shape} {A : ℝ}
    (hC : |SourcePhaseRateDifference.coefficientA p q|+|SourcePhaseRateDifference.coefficientU p q|+
      |SourcePhaseRateDifference.coefficientV p q| ≤ A) :
    |SourcePhaseRateDifference.coefficientA p q*(p.1-q.1)+SourcePhaseRateDifference.coefficientU p q*(p.2.1-q.2.1)+
      SourcePhaseRateDifference.coefficientV p q*(p.2.2-q.2.2)| ≤ A*‖p-q‖ := by
  let ca := SourcePhaseRateDifference.coefficientA p q
  let cu := SourcePhaseRateDifference.coefficientU p q
  let cv := SourcePhaseRateDifference.coefficientV p q
  have ha : |p.1-q.1| ≤ ‖p-q‖ := norm_fst_le (p-q)
  have hu : |p.2.1-q.2.1| ≤ ‖p-q‖ := (norm_fst_le (p-q).2).trans (norm_snd_le (p-q))
  have hv : |p.2.2-q.2.2| ≤ ‖p-q‖ := (norm_snd_le (p-q).2).trans (norm_snd_le (p-q))
  calc
    _ ≤ (|ca*(p.1-q.1)|+|cu*(p.2.1-q.2.1)|)+|cv*(p.2.2-q.2.2)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (|ca|+|cu|+|cv|)*‖p-q‖ := by
      simp only [abs_mul,add_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hu (abs_nonneg _))) (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (norm_nonneg _)

/-- One Lipschitz constant for the internal chart rates is fixed before
the histories, receiver and time. The shape and phase residuals below
are the literal signed four-term projections on those histories. -/
theorem exists_bound : ∃ C ≥ (1:ℝ), ∀ (q L T tin s : ℝ) (n N : ℕ)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ),
    let τ := tau q L n
    let α := positionRatio q L n
    let t := time tin τ s
    let P := fun h z => actualParameters q L (μ h) n (Φ (Fin.last n) h) (time tin τ z)
    let X := fun z => α⁻¹ • ((P 1 z).2.2-(P 0 z).2.2)
    let RS := (shapeTerms q L t n N Ω μ Φ).1
    let RP := (phaseTerms q L t n N Ω μ Φ).1
    (∀ h, (P h s).1 ∈ smallSaddleBox) →
    FineTriangularData q L T t tin s n N Ω μ Φ → FinePhaseJetData q L t tin s n N Ω μ Φ →
    ∀ v : Plane, HasDerivAt X v s →
    ∃ w : FullChartSmooth.Parameters, HasDerivAt (fun z => P 1 z-P 0 z) w s ∧
      ‖w‖ ≤ C*‖P 1 s-P 0 s‖+‖RS‖+|RP|+α*‖v‖ ∧
      ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, (‖P 1 (s+h)-P 0 (s+h)‖-‖P 1 s-P 0 s‖)/h ≤
        C*‖P 1 s-P 0 s‖+‖RS‖+|RP|+α*‖v‖+ε := by
  obtain ⟨Cs,hCs,hSf⟩ := SourceCoarseShapeRate.exists_bound
  obtain ⟨Cp,hCp,hPf⟩ := SourcePhaseRateDifference.exists_bound
  let C := max Cs Cp
  refine ⟨C,hCs.trans (le_max_left _ _),?_⟩
  intro q L T tin s n N Ω μ Φ
  dsimp only
  let τ := tau q L n
  let α := positionRatio q L n
  let P := fun h z => actualParameters q L (μ h) n (Φ (Fin.last n) h) (time tin τ z)
  let t := time tin τ s
  let p := fun h => P h s
  let R := (shapeTerms q L t n N Ω μ Φ).1
  let Rφ := (phaseTerms q L t n N Ω μ Φ).1
  let c := SourceCoarseShapeRate.central (p 1).1-SourceCoarseShapeRate.central (p 0).1
  let g := coordinatePhaseRate (p 1).1-coordinatePhaseRate (p 0).1
  intro hBox hTri hJet v hX
  have hA : HasDerivAt (fun z => (P 1 z).1.1-(P 0 z).1.1) (c+R).1 s := by
    change HasDerivAt _ (0-0+R.1) _
    rw [sub_self,zero_add]
    exact hTri.2.1
  have hU : HasDerivAt (fun z => (P 1 z).1.2.1-(P 0 z).1.2.1) (c+R).2.1 s := by
    change HasDerivAt _ ((coordinateRate (p 1).1*(p 1).1.2.1-coordinateRate (p 0).1*(p 0).1.2.1)+R.2.1) _
    rw [SourceSaddleRateDifference.expanding_difference (hBox 1) (hBox 0)]
    exact hTri.2.2.1
  have hV : HasDerivAt (fun z => (P 1 z).1.2.2-(P 0 z).1.2.2) (c+R).2.2 s := by
    change HasDerivAt _ ((-coordinateRate (p 1).1*(p 1).1.2.2-(-coordinateRate (p 0).1*(p 0).1.2.2))+R.2.2) _
    rw [show -coordinateRate (p 1).1*(p 1).1.2.2-(-coordinateRate (p 0).1*(p 0).1.2.2)=
      -coordinateRate (p 1).1*(p 1).1.2.2+coordinateRate (p 0).1*(p 0).1.2.2 by ring,
      SourceStableRateDifference.stable_difference (hBox 1) (hBox 0)]
    exact hTri.2.2.2
  have hShape : HasDerivAt (fun z => (P 1 z).1-(P 0 z).1) (c+R) s := hA.prodMk (hU.prodMk hV)
  have hg := SourcePhaseRateDifference.column_difference (hBox 1) (hBox 0)
  have hPhase : HasDerivAt (fun z => (P 1 z).2.1-(P 0 z).2.1) (g+Rφ) s := by
    dsimp only [g]; rw [hg]; exact hJet.2.2.1
  have hRaw : HasDerivAt (fun z => (P 1 z).2.2-(P 0 z).2.2) (α • v) s := by
    have htemp := hX.const_smul α
    change HasDerivAt (fun z => α • (α⁻¹ • ((P 1 z).2.2-(P 0 z).2.2))) (α • v) s at htemp
    simpa only [smul_smul,mul_inv_cancel₀ (show α ≠ 0 from (positionRatio_pos q L n).ne'),one_smul] using htemp
  let w : FullChartSmooth.Parameters := (c+R,g+Rφ,α • v)
  have hw : HasDerivAt (fun z => P 1 z-P 0 z) w s := hShape.prodMk (hPhase.prodMk hRaw)
  let D := ‖p 1-p 0‖
  have hd : ‖(p 1).1-(p 0).1‖ ≤ D := norm_fst_le (p 1-p 0)
  have hcd : ‖c‖ ≤ C*D := (hSf _ (hBox 1) _ (hBox 0)).trans
    (mul_le_mul (le_max_left _ _) hd (norm_nonneg _) (zero_le_one.trans (hCs.trans (le_max_left _ _))))
  have hgd : |g| ≤ C*D := by
    dsimp only [g]; rw [hg]
    exact (phase_columns (hPf _ (hBox 1) _ (hBox 0)).2).trans
      (mul_le_mul (le_max_right _ _) hd (norm_nonneg _) (zero_le_one.trans (hCp.trans (le_max_right _ _))))
  have hα : 0 ≤ α := (positionRatio_pos q L n).le
  have hsd := (norm_add_le c R).trans (add_le_add hcd (le_refl ‖R‖))
  have hpd := (abs_add_le g Rφ).trans (add_le_add hgd (le_refl |Rφ|))
  have hNorm : ‖w‖ ≤ C*D+‖R‖+|Rφ|+α*‖v‖ := by
    apply norm_prod_le_iff.mpr
    refine ⟨?_,norm_prod_le_iff.mpr ⟨?_,?_⟩⟩
    · linarith only [hsd,abs_nonneg Rφ,mul_nonneg hα (norm_nonneg v)]
    · change |g+Rφ| ≤ _
      linarith only [hpd,norm_nonneg R,mul_nonneg hα (norm_nonneg v)]
    · rw [norm_smul,Real.norm_of_nonneg hα]
      linarith only [hcd,norm_nonneg c,norm_nonneg R,abs_nonneg Rφ]
  exact ⟨w,hw,hNorm,fun _ he => InteriorRightSlopeIntegral.norm_slope hw hNorm he⟩

end EulerLean.Patch.PresectionFineChartRate
