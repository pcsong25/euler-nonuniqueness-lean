import EulerLean.Patch.MovingReceiverProjection
/-! Exact weighted cost of freezing the moving adjacent line for (5.23).
The receiver's age is measured from the original physical zero. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverLineProjectionPrice
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField SourceNormalizationJetsC1
open SignedMoment RemoteGradient KernelGradient KernelGradientCancellation ReceiverCoefficient
open CorrectedEnergyStatic SelectedCurrentAdjacentLineHelper MaterialLineQuadrupole
open PhysicalUpperExpandingProjectionC1 CurrentWeightedDifferenceIntegral WeightedPhysicalGradientTails
open scoped ENNReal Topology

open MovingReceiverProjection
open private moving_continuous from EulerLean.Patch.MovingReceiverProjection

theorem line {lam ap C₀:ℝ} (hlam:0<lam) (hap:0<ap) (hC₀:0≤C₀) :
    ∃P≥(0:ℝ),∀{q L:ℝ},3≤q → Real.log 8≤L → ∀ {k N : ℕ} {te S T δ K a₀ : ℝ} {Ω : ℝ → Plane → ℝ}
      {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} {u : ℝ → VortexState},
      a₀ < 0 → TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u →
      0 ≤ te → 0 ≤ S → δ ≤ 1/64 →
      CurrentAdjacentData q L δ ap T te S k N Ω μ →
      ∀ θ : ℝ, ∀ p : ℝ → FullChartSmooth.Parameters, ContinuousOn p (Icc (0:ℝ) S) →
      (∀ s ∈ Icc (0:ℝ) S, (p s).1 ∈ smallSaddleBox ∧ ‖(p s).2.2‖ ≤ 1/16) →
      ∀ a : ℝ → ℝ, IntegrableOn a (Icc 0 S) →
      (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), lam/2 ≤ a s) →
      ContinuousOn (signal q L te k μ u θ p) (Icc (0:ℝ) S) ∧
      Weighted a (fun s => |signal q L te k μ u θ p s-affineU (p s) (B (actualMoment u (timeRatio q L k) θ s))|) S (P*(1+te/tau q L k)*(tau q L k*h L^beta q+positionRatio q L k)) := by
  obtain ⟨C,hC,hCompare⟩ := ReceiverAffineChartReplacement.bounds
  obtain ⟨W,hW,hFreeze⟩ := MaterialLineQuadrupole.weighted hlam
  let G := 2*(2*(256/(ap/2)^2+8/(ap/2))+272)
  let P := C*W*G*(C₀+4)
  have hP : 0 ≤ P := by dsimp only [P,G]; positivity
  refine ⟨P,hP,?_⟩
  intro q L hq hL k N te S T δ K a₀ Ω μ u ha₀ hSource hte hS hδ hLine θ p hp hBox a ha hRate
  have hL0 := L_pos_of_log_eight_le hL
  let ε := epsilon q L k
  let r := timeRatio q L k
  let Q := moving q L te k μ u θ
  let M := fun s => B (actualMoment u r θ s)
  let err := fun s => |signal q L te k μ u θ p s-affineU (p s) (M s)|
  have hε : 0 < ε := epsilon_pos hL0 q k
  have hQ : ContinuousOn Q (Icc (0:ℝ) S) := moving_continuous hL0 hte ha₀ hSource hLine θ
  have hM : ContinuousOn M (Icc (0:ℝ) S) := by
    dsimp only [M]; simp_rw [B_eq_antiLinear]
    have h := MaterialLineQuadrupole.moment_continuous (S:=S) ha₀ (timeRatio_pos q L k) hSource θ
    exact continuous_antiLinear.comp_continuousOn (((h.clm_apply continuousOn_const).add ((h.clm_apply continuousOn_const).const_mul Complex.I)).star.const_mul (-3*Complex.I))
  have hSig : ContinuousOn (signal q L te k μ u θ p) (Icc (0:ℝ) S) :=
    (ReceiverAffineChartReplacement.continuous_affine hp hQ hBox).div_const ε
  have hE : ContinuousOn err (Icc (0:ℝ) S) := (hSig.sub (ReceiverAffineChartReplacement.continuous_affine hp hM hBox)).abs
  have hPr := hFreeze hq hL hap hδ hte hS ha₀ hC₀ hSource hLine θ a ha hRate
  have hPt (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : err s ≤ C*freezingError q L te k μ u θ s := by
    obtain ⟨hB,hξ⟩ := hBox s hs
    have hh := (hCompare (p s) (p s) hB hB hξ hξ (Q s) (ε • M s)).1
    have he : affineU (p s) (ε • M s)=ε*affineU (p s) (M s) :=
      congrArg (fun y : SourceShapeProjection.Shape => y.2.1) (SourceShapeProjection.projected_smul (p s) ε (fun x => M s x))
    rw [sub_self,norm_zero,mul_zero,zero_add,he] at hh
    have hdiv : affineU (p s) (Q s)/ε-affineU (p s) (M s)=(affineU (p s) (Q s)-ε*affineU (p s) (M s))/ε := by field_simp
    change |affineU (p s) (Q s)/ε-affineU (p s) (M s)| ≤ C*(‖Q s-ε • M s‖/ε)
    rw [hdiv,abs_div,abs_of_pos hε,←mul_div_assoc]
    exact div_le_div_of_nonneg_right hh hε.le
  obtain ⟨_,_,hWeight⟩ := FullAgeQuadraticWeightedCostHelper.bounds hlam
  have hw := (hWeight (s0:=0) (r:=0) hS le_rfl le_rfl zero_le_one a ha hRate).1
  have hWI : IntegrableOn (fun s => weight a s*err s) (Icc 0 S) := (hw.mul hE).integrableOn_compact isCompact_Icc
  have hInt := intervalIntegral.integral_mono_on hS ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hWI)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hPr.2.2.1).const_mul C) (fun s hs =>
      (mul_le_mul_of_nonneg_left (hPt s hs) (Real.exp_pos _).le).trans_eq (by dsimp only [weight]; ring))
  rw [intervalIntegral.integral_const_mul] at hInt
  have hBd := hInt.trans (mul_le_mul_of_nonneg_left hPr.2.2.2 hC.le)
  exact ⟨hSig,hE,hE.integrableOn_compact isCompact_Icc,hWI,hBd.trans_eq (by dsimp only [P,G];ring)⟩

end EulerLean.Patch.ReceiverLineProjectionPrice
