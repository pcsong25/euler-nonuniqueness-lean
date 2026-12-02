/-
The actual finite radius lift as a continuous linear map. Its operator
norm may depend on the finite band; the subsequent bounds on actual
Galerkin derivatives do not. This map permits genuine Banach chain rules
at a fixed smaller positive radius while preserving the SAME physical
Fourier coefficients of the radius-zero trajectory. No weighted types
are identified and no trajectory or derivative bound is assumed.
-/
import EulerLean.Patch.WienerGalerkinUniformExistence

noncomputable section
namespace EulerLean.Patch.WienerFiniteRadiusLinear
open Set WeightedWienerSpace CircularMultiplier WienerFiniteHighBand WienerFiniteRadiusLift
open WienerRealGalerkinState WienerCoupledGalerkin WienerGalerkinCoefficientPath
local notation "E" => Space ℤ

def operator (ρ : ℝ) (N : ℕ) : E →L[ℂ] E :=
  ∑ m∈band N,(lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 1 m).comp
    ((weight ρ 1 m:ℂ) • coefficientCLM (weight 0 1) m)

theorem operator_eq_lift (ρ : ℝ) (N : ℕ) (g : E) : operator ρ N g=lift ρ N g := by
  apply lp.ext
  funext m
  simp only [operator,_root_.sum_apply,ContinuousLinearMap.comp_apply,_root_.smul_apply,
    lp.singleContinuousLinearMap_apply,coefficientCLM_apply,smul_eq_mul,lp.coeFn_sum,lp.single_apply,
    Finset.sum_apply,Finset.sum_pi_single,lift,ofCoefficients]
  by_cases hm : m∈band N <;> simp only [truncate,indicator_apply,Finset.mem_coe,hm,if_true,if_false,mul_zero]

theorem physical_coefficients (ρ : ℝ) (N : ℕ) (g : E) :
    coefficients (weight ρ 1) (operator ρ N g)=truncate N (coefficients (weight 0 1) g) := by
  rw [operator_eq_lift,coefficients_lift]

theorem norm_lift_mono {ρ σ : ℝ} (h : ρ≤σ) (N : ℕ) (g : E) : ‖lift ρ N g‖≤‖lift σ N g‖ := by
  rw [norm_lift,norm_lift]
  unfold WienerMovingRadiusRate.energy
  apply Finset.sum_le_sum
  intro m hm
  exact mul_le_mul_of_nonneg_right (WienerRadiusRestriction.weight_mono h 1 m) (norm_nonneg _)

def stateOperator (ρ : ℝ) (N : ℕ) : states N →L[ℝ] E :=
  ((operator ρ N).restrictScalars ℝ).comp ((shapeMap N).comp (states N).subtypeL)

theorem stateOperator_eq (ρ : ℝ) (N : ℕ) (a : states N) :
    stateOperator ρ N a=lift ρ N ((a:State N).2:E) := operator_eq_lift ρ N _

theorem contDiffOn_path (ρ : ℝ) {N : ℕ} {γ : ℝ → states N} {J : Set ℝ}
    (hγ : ContDiffOn ℝ 1 γ J) : ContDiffOn ℝ 1 (fun t => lift ρ N ((γ t:State N).2:E)) J := by
  have hh := (stateOperator ρ N).contDiff.comp_contDiffOn hγ
  simpa only [Function.comp_def,stateOperator_eq] using hh

theorem hasDerivAt_path (ρ : ℝ) {N : ℕ} {γ : ℝ → states N} {t : ℝ} {γ' : states N}
    (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun t => lift ρ N ((γ t:State N).2:E)) (stateOperator ρ N γ') t := by
  have hh := @HasFDerivAt.comp_hasDerivAt ℝ _ (states N) (states N).normedAddCommGroup
    (states N).normedSpace E inferInstance inferInstance γ γ' t
    (stateOperator ρ N) (stateOperator ρ N) (stateOperator ρ N).hasFDerivAt hγ
  simpa only [Function.comp_def,stateOperator_eq] using hh

end EulerLean.Patch.WienerFiniteRadiusLinear
