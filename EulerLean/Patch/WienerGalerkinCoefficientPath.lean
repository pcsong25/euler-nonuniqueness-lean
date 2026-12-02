/-
Actual physical Fourier coefficient paths of the SAME real coupled
Galerkin trajectory, source PDF86. A genuine continuous linear functional
extracts the radius-zero physical coefficients. Its actual chain rule
identifies every coefficient derivative with the literal shape field,
then separates the exact purely imaginary source frequency. No coefficient
ODE, norm derivative, higher regularity or growth bound is assigned.
-/
import EulerLean.Patch.WienerGalerkinCurveRegularity
import EulerLean.Patch.WienerFiniteRadiusLift

noncomputable section
namespace EulerLean.Patch.WienerGalerkinCoefficientPath
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerFiniteHighBand
open WienerCoupledGalerkin WienerRealGalerkinState WienerFiniteRadiusLift
local notation "E" => Space ℤ

def coefficientMap (N : ℕ) (m : ℤ) : states N →L[ℝ] ℂ :=
  ((coefficientCLM (weight 0 1) m).restrictScalars ℝ).comp ((shapeMap N).comp (states N).subtypeL)
def coefficientPath {N : ℕ} (γ : ℝ → states N) (m : ℤ) (t : ℝ) : ℂ := coefficientMap N m (γ t)

theorem coefficientPath_eq {N : ℕ} (γ : ℝ → states N) (m : ℤ) (t : ℝ) :
    coefficientPath γ m t=coefficients (weight 0 1) ((γ t:State N).2:E) m := rfl

theorem coefficientPath_contDiffOn {N : ℕ} {γ : ℝ → states N} {J : Set ℝ}
    (hγ : ContDiffOn ℝ 1 γ J) (m : ℤ) : ContDiffOn ℝ 1 (coefficientPath γ m) J := by
  change ContDiffOn ℝ 1 (fun t => coefficientMap N m (γ t)) J
  exact (coefficientMap N m).contDiff.comp_contDiffOn hγ

theorem coefficientPath_zero_off_band {N : ℕ} (γ : ℝ → states N) (m : ℤ) (hm : m∉band N) (t : ℝ) :
    coefficientPath γ m t=0 := by
  rw [coefficientPath_eq,← projection_eq_of_range N (γ t:State N).2,coefficients_projection]
  simp only [truncate,indicator_of_notMem hm]

def residual {N : ℕ} (η ε : ℝ) (V : ℝ → Plane → Plane) (γ : ℝ → states N) (t : ℝ) (m : ℤ) : ℂ :=
  coefficients (weight 0 1) (shapeField (by norm_num : (0:ℝ)≤0) η ε (V (η^2*t)) N
    (γ t:State N).1 ((γ t:State N).2:E)) m-frequency ε m*coefficientPath γ m t

theorem frequency_skew (ε : ℝ) (m : ℤ) :
    frequency ε m=Complex.I*((-ε*((m:ℝ)-(m.sign:ℝ)):ℝ):ℂ) := by
  simp only [frequency,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_sub]
  ring

theorem hasDerivAt_coefficient {N : ℕ} {γ : ℝ → states N} {η ε t : ℝ} {V : ℝ → Plane → Plane}
    (hγ : HasDerivAt γ (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t)
    (hg : ‖((γ t:State N).2:E)‖≤1/64) {S : Set Plane} (hV : ContinuousOn (V (η^2*t)) S)
    {R : ℝ} (hball : closedBall (γ t:State N).1 R⊆S) (hη : 0<η) (hηR : η≤R/4) (m : ℤ) :
    HasDerivAt (coefficientPath γ m)
      (coefficients (weight 0 1) (shapeField (by norm_num : (0:ℝ)≤0) η ε (V (η^2*t)) N
        (γ t:State N).1 ((γ t:State N).2:E)) m) t := by
  have hd := @HasFDerivAt.comp_hasDerivAt ℝ _ (states N) (states N).normedAddCommGroup
    (states N).normedSpace ℂ inferInstance inferInstance γ
    (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t
    (coefficientMap N m) (coefficientMap N m) (coefficientMap N m).hasFDerivAt hγ
  change HasDerivAt (coefficientPath γ m) _ t at hd
  apply hd.congr_deriv
  change coefficients (weight 0 1) ((realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t):State N).2:E) m=_
  rw [realField_eq (by norm_num : (0:ℝ)≤0) η ε V N t (γ t) hg hV hball hη hηR]
  rfl

theorem hasDerivAt_coefficient_skew {N : ℕ} {γ : ℝ → states N} {η ε t : ℝ} {V : ℝ → Plane → Plane}
    (hγ : HasDerivAt γ (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t)
    (hg : ‖((γ t:State N).2:E)‖≤1/64) {S : Set Plane} (hV : ContinuousOn (V (η^2*t)) S)
    {R : ℝ} (hball : closedBall (γ t:State N).1 R⊆S) (hη : 0<η) (hηR : η≤R/4) (m : ℤ) :
    HasDerivAt (coefficientPath γ m)
      ((Complex.I*((-ε*((m:ℝ)-(m.sign:ℝ)):ℝ):ℂ))*coefficientPath γ m t+residual η ε V γ t m) t := by
  apply (hasDerivAt_coefficient hγ hg hV hball hη hηR m).congr_deriv
  rw [← frequency_skew]
  unfold residual
  ring

end EulerLean.Patch.WienerGalerkinCoefficientPath
