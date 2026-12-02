/-
Actual finite high-mode SELF component for source PDF86 Galerkin work.
Input and output use the SAME symmetric band2<=|m|<=N. The physical
coefficient field is the exact source diagonal -i*epsilon*(m-sign(m))
plus the proved reduced area remainder, followed by actual finite projection.
Finite weighted summability is proved BEFORE the complete-space lift.
The output lies in the actual finite-dimensional real range and preserves
coefficient reality. On the closed W1 ball1/64 its genuine Lipschitz constant
is |epsilon|*(N+1)*(1+4096*(2exp(rho)+1)^2). No higher norm or desired
Lipschitz certificate is an input. This N-dependent bound makes no
cutoff-uniform time estimate. This module does NOT construct the full
coupled centroid/shape field, exterior forcing, any trajectory or contour PDE.
The actual centroid-average equation remains an explicit next obligation.
-/
import EulerLean.Patch.WienerFiniteHighBand
import EulerLean.Patch.ChartAreaNormalRemainder
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
namespace EulerLean.Patch.WienerSelfGalerkin
open Set Metric WeightedWienerSpace WienerProjections WienerFiniteHighBand CircularMultiplier
open WienerNormalRemainder WienerLogDifference RadialNormalRemainder
local notation "E" => Space ℤ

theorem norm_frequency_le (ε : ℝ) (m : ℤ) : ‖frequency ε m‖≤|ε| *(1+|(m:ℝ)|) := by
  by_cases hm : 2≤|(m:ℝ)|
  · simp only [frequency,norm_neg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_frequency_factor hm]
    exact mul_le_mul_of_nonneg_left (by linarith only : |(m:ℝ)|-1≤1+|(m:ℝ)|) (abs_nonneg ε)
  · rw [frequency_zero_of_low ε (lt_of_not_ge hm),norm_zero]
    positivity

theorem diagonal_weighted (ρ ε : ℝ) {F : ℤ → ℂ}
    (hF : Summable (fun m => weight ρ 2 m*‖F m‖)) :
    Summable (fun m => weight ρ 1 m*‖diagonal ε F m‖) ∧
      wienerNorm ρ 1 (diagonal ε F)≤|ε| *wienerNorm ρ 2 F := by
  have hp (m : ℤ) : weight ρ 1 m*‖diagonal ε F m‖≤|ε| *(weight ρ 2 m*‖F m‖) := by
    rw [CircularMultiplier.diagonal,norm_mul]
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_frequency_le ε m) (norm_nonneg (F m)))
      (weight_pos ρ 1 m).le
    exact hh.trans_eq (by unfold weight; simp only [pow_one,pow_two]; ring)
  have hs := (hF.mul_left |ε|).of_nonneg_of_le (fun m => mul_nonneg (weight_pos ρ 1 m).le (norm_nonneg _)) hp
  have hb := Summable.tsum_le_tsum hp hs (hF.mul_left |ε|)
  rw [hF.tsum_mul_left] at hb
  exact ⟨hs,hb⟩

def selfCoefficients {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ) (g : E) : ℤ → ℂ :=
  truncate N (diagonal ε (coefficients (weight ρ 1) (projection N g))+
    ChartAreaNormalRemainder.reducedCoefficients hρ ε (projection N g))

theorem self_summable {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N k : ℕ) (g : E) :
    Summable (fun m => weight ρ k m*‖selfCoefficients hρ ε N g m‖) := truncate_summable ρ k N _

def selfField {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ) (g : E) : E :=
  ofCoefficients (weight_pos ρ 1) (selfCoefficients hρ ε N g) (self_summable hρ ε N 1 g)

theorem coefficients_selfField {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ) (g : E) :
    coefficients (weight ρ 1) (selfField hρ ε N g)=selfCoefficients hρ ε N g :=
  coefficients_ofCoefficients (weight_pos ρ 1) _ _

theorem projection_selfField {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ) (g : E) :
    projection N (selfField hρ ε N g)=selfField hρ ε N g := by
  apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
  rw [coefficients_projection,coefficients_selfField]
  exact truncate_idempotent _ _

theorem selfField_mem_range {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ) (g : E) :
    selfField hρ ε N g∈(projection N).toLinearMap.range :=
  ⟨selfField hρ ε N g,projection_selfField hρ ε N g⟩

theorem low_selfField {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ) (g : E) : low (selfField hρ ε N g)=0 := by
  rw [← projection_selfField hρ ε N g]
  exact projection_low _ _

theorem selfCoefficients_difference {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ) (g h : E) :
    selfCoefficients hρ ε N g-selfCoefficients hρ ε N h=
      truncate N (diagonal ε (coefficients (weight ρ 1) (projection N (g-h)))+
        (ChartAreaNormalRemainder.reducedCoefficients hρ ε (projection N g)-
          ChartAreaNormalRemainder.reducedCoefficients hρ ε (projection N h))) := by
  rw [selfCoefficients,selfCoefficients,← truncate_sub]
  congr 1
  funext m
  simp only [map_sub,coefficients_sub,Pi.sub_apply,Pi.add_apply,CircularMultiplier.diagonal,mul_sub]
  ring

theorem nonlinear_difference_bound {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ) (g h : E)
    (hg : ‖g‖≤1/64) (hh : ‖h‖≤1/64) :
    Summable (fun m => weight ρ 1 m*‖(ChartAreaNormalRemainder.reducedCoefficients hρ ε (projection N g)-
      ChartAreaNormalRemainder.reducedCoefficients hρ ε (projection N h)) m‖) ∧
      wienerNorm ρ 1 (ChartAreaNormalRemainder.reducedCoefficients hρ ε (projection N g)-
        ChartAreaNormalRemainder.reducedCoefficients hρ ε (projection N h)) ≤
          4096* |ε| *phase ρ^2*(N+1:ℝ)*‖g-h‖ := by
  have hPg := norm_projection_le N g
  have hPh := norm_projection_le N h
  have hPg2 := projection_gain ρ N g
  have hPh2 := projection_gain ρ N h
  have hPd2 := projection_gain ρ N (g-h)
  have hPd := norm_projection_le N (g-h)
  have hsub : projection N g-projection N h=projection N (g-h) := (map_sub (projection N) g h).symm
  rw [← hsub] at hPd2 hPd
  have hN := ChartAreaNormalRemainder.reduced_difference hρ ε (projection N g) (projection N h)
    (hPg.trans hg) (hPh.trans hh) (projection_low N g) (projection_low N h) hPg2.1 hPh2.1
  have hn := RegularLogRemainderDifference.wienerNorm_nonneg
  have hP1 := mul_le_mul (add_le_add hPg hPh) hPd2.2 (hn ρ 2 _)
    (add_nonneg (norm_nonneg g) (norm_nonneg h))
  have hsum2 : wienerNorm ρ 2 (coefficients (weight ρ 1) (projection N g))+
      wienerNorm ρ 2 (coefficients (weight ρ 1) (projection N h))≤(N+1:ℝ)*(‖g‖+‖h‖) :=
    (add_le_add hPg2.2 hPh2.2).trans_eq (by ring)
  have hP2 := mul_le_mul hsum2 hPd (norm_nonneg _)
    (mul_nonneg (by positivity : 0≤(N+1:ℝ)) (add_nonneg (norm_nonneg g) (norm_nonneg h)))
  have hsmall : ‖g‖+‖h‖≤(1/32:ℝ) := by linarith only [hg,hh]
  have hsmallD := mul_le_mul_of_nonneg_right hsmall
    (mul_nonneg (by positivity : 0≤(N+1:ℝ)) (norm_nonneg (g-h)))
  have harg : (‖projection N g‖+‖projection N h‖)*
      wienerNorm ρ 2 (coefficients (weight ρ 1) (projection N g-projection N h))+
        (wienerNorm ρ 2 (coefficients (weight ρ 1) (projection N g))+
          wienerNorm ρ 2 (coefficients (weight ρ 1) (projection N h)))*‖projection N g-projection N h‖≤
            (1/16:ℝ)*(N+1:ℝ)*‖g-h‖ := by nlinarith only [hP1,hP2,hsmallD]
  have hScale := mul_le_mul_of_nonneg_left harg (by positivity : 0≤65536* |ε| *phase ρ^2)
  refine ⟨hN.1,?_⟩
  exact (hN.2.trans hScale).trans_eq (by ring)

def lipschitzConstant (ρ ε : ℝ) (N : ℕ) : ℝ := |ε| *(N+1:ℝ)*(1+4096*phase ρ^2)

theorem lipschitzConstant_nonneg (ρ ε : ℝ) (N : ℕ) : 0≤lipschitzConstant ρ ε N := by
  unfold lipschitzConstant
  positivity

theorem norm_selfField_sub_le {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ) (g h : E)
    (hg : ‖g‖≤1/64) (hh : ‖h‖≤1/64) :
    ‖selfField hρ ε N g-selfField hρ ε N h‖≤lipschitzConstant ρ ε N*‖g-h‖ := by
  have hD2 := projection_gain ρ N (g-h)
  have hL := diagonal_weighted ρ ε hD2.1
  have hNL := nonlinear_difference_bound hρ ε N g h hg hh
  have hAdd := weighted_add (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) _ _ hL.1 hNL.1
  have hTrunc := truncate_weighted ρ 1 N hAdd.1
  have he : ‖selfField hρ ε N g-selfField hρ ε N h‖=
      wienerNorm ρ 1 (selfCoefficients hρ ε N g-selfCoefficients hρ ε N h) := by
    rw [norm_eq_wienerNorm,coefficients_sub,coefficients_selfField,coefficients_selfField]
  rw [he,selfCoefficients_difference]
  have hlinear := hL.2.trans (mul_le_mul_of_nonneg_left hD2.2 (abs_nonneg ε))
  have hb := hTrunc.trans (hAdd.2.trans (add_le_add hlinear hNL.2))
  exact hb.trans_eq (by unfold lipschitzConstant; ring)

theorem lipschitzOn_selfField {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ) :
    LipschitzOnWith ⟨lipschitzConstant ρ ε N,lipschitzConstant_nonneg ρ ε N⟩ (selfField hρ ε N)
      (closedBall (0:E) (1/64)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro g hg h hh
  change dist (selfField hρ ε N g) (selfField hρ ε N h)≤lipschitzConstant ρ ε N*dist g h
  rw [dist_eq_norm,dist_eq_norm]
  exact norm_selfField_sub_le hρ ε N g h
    (mem_closedBall_zero_iff.mp hg) (mem_closedBall_zero_iff.mp hh)


theorem finiteDimensional_range_real (N : ℕ) :
    FiniteDimensional ℝ (projection N).toLinearMap.range := by
  have := finiteDimensional_range N
  exact FiniteDimensional.trans ℝ ℂ ((projection N).toLinearMap.range)

theorem frequency_reality (ε : ℝ) (m : ℤ) : frequency ε (-m)=star (frequency ε m) := by
  simp [frequency,Int.sign_neg]
  ring

theorem selfCoefficients_reality {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ) (g : E)
    (hg : ‖g‖≤1/64) (hr : WienerReality.reality g=g) (m : ℤ) :
    selfCoefficients hρ ε N g (-m)=star (selfCoefficients hρ ε N g m) := by
  have hPg := (norm_projection_le N g).trans hg
  have hPr : WienerReality.reality (projection N g)=projection N g := by rw [projection_reflection,hr]
  have hcoeff := WienerReality.coefficients_conjugate_symmetric (weight ρ 1) (WienerReality.even_weight ρ 1) _ hPr
  have hNL := ChartAreaNormalRemainder.reduced_reality hρ ε (projection N g) hPg
    (projection_low N g) (projection_gain ρ N g).1 hPr
  apply truncate_reality N _ m
  intro n
  simp only [Pi.add_apply,CircularMultiplier.diagonal,frequency_reality,hcoeff,hNL,star_add,star_mul]
  ring

theorem selfField_reality {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ) (g : E)
    (hg : ‖g‖≤1/64) (hr : WienerReality.reality g=g) :
    WienerReality.reality (selfField hρ ε N g)=selfField hρ ε N g := by
  apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
  rw [WienerReality.coefficients_reality (weight ρ 1) (WienerReality.even_weight ρ 1),coefficients_selfField]
  funext m
  simp only [WienerReality.coefficientReflection,selfCoefficients_reality hρ ε N g hg hr,star_star]

end EulerLean.Patch.WienerSelfGalerkin
