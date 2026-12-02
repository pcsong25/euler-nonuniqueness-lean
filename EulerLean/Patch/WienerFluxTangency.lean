/-
Genuine low-mode tangency from physical fluxes, source (7.14), pp.82/86.
The actual derivatives of the established convolution polynomial are
computed in the SAME complete Wiener space. The actual zero boundary
mass and first-moment flux equations imply its full low differential
vanishes. No tangent field, contour evolution or low-mode ODE is assumed.
-/
import EulerLean.Patch.RadialFluxFourier

noncomputable section
namespace EulerLean.Patch.WienerFluxTangency
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections WienerLowChart
open WienerLowChartAnalytic WienerAreaTangentUniqueness FourierRadialConstraints FourierAngularDerivative
open WienerConvolution
local notation "E" => Space ℤ
variable {ρ : ℝ} (hρ : 0≤ρ)

theorem differentialSquare_coefficients (r k : E) (m : ℤ) :
    coefficients (CircularMultiplier.weight ρ 1) (differentialSquare hρ 1 r k) m=
      2*convolution (coefficients (CircularMultiplier.weight ρ 1) r)
        (coefficients (CircularMultiplier.weight ρ 1) k) m := by
  change coefficients _ (productOperator hρ 1 r k+productOperator hρ 1 k r) m=_
  rw [product_comm hρ k r,WeightedWienerAlgebra.coefficients_add,coefficients_productOperator]
  simp only [Pi.add_apply]
  ring

theorem differentialCube_coefficients (r k : E) (m : ℤ) :
    coefficients (CircularMultiplier.weight ρ 1) (differentialCube hρ 1 r k) m=
      3*convolution (coefficients (CircularMultiplier.weight ρ 1) r)
        (convolution (coefficients (CircularMultiplier.weight ρ 1) r)
          (coefficients (CircularMultiplier.weight ρ 1) k)) m := by
  have hA : productOperator hρ 1 k (square hρ 1 r)=
      productOperator hρ 1 r (productOperator hρ 1 r k) := by
    rw [product_comm hρ k (square hρ 1 r)]
    exact WeightedWienerLaws.multiply_assoc (CircularMultiplier.weight ρ 1) (one_le_weight hρ 1)
      (weight_submultiplicative hρ 1) r r k
  have hD : differentialCube hρ 1 r k=
      productOperator hρ 1 r (productOperator hρ 1 r k)+
      productOperator hρ 1 r (productOperator hρ 1 r k)+
      productOperator hρ 1 r (productOperator hρ 1 r k) := by
    change productOperator hρ 1 r (productOperator hρ 1 r k+productOperator hρ 1 k r)+
      productOperator hρ 1 k (square hρ 1 r)=_
    rw [product_comm hρ k r,hA,map_add]
  rw [hD]
  simp only [WeightedWienerAlgebra.coefficients_add,Pi.add_apply,coefficients_productOperator]
  ring

theorem low_differential_zero (r k : E)
    (hzero : coefficients (CircularMultiplier.weight ρ 1) k 0=
      -convolution (coefficients (CircularMultiplier.weight ρ 1) r)
        (coefficients (CircularMultiplier.weight ρ 1) k) 0)
    (hfirst : ∀m:ℤ,m= -1 ∨ m=1 → coefficients (CircularMultiplier.weight ρ 1) k m=
      -2*convolution (coefficients (CircularMultiplier.weight ρ 1) r)
        (coefficients (CircularMultiplier.weight ρ 1) k) m-
      convolution (coefficients (CircularMultiplier.weight ρ 1) r)
        (convolution (coefficients (CircularMultiplier.weight ρ 1) r)
          (coefficients (CircularMultiplier.weight ρ 1) k)) m) :
    constraintDifferential hρ r k=0 := by
  apply sub_eq_zero.mpr
  change low k=differential hρ 1 r k
  rw [differential_apply]
  apply WeightedWienerAlgebra.coefficients_injective (CircularMultiplier.weight_pos ρ 1)
  funext m
  by_cases hm0:m=0
  · subst m
    rw [coefficients_low,indicator_of_mem (by norm_num [lowSet]),coefficient_rhs_zero,
      differentialSquare_coefficients,hzero]
    ring
  · by_cases hm1:m= -1 ∨ m=1
    · rw [coefficients_low,indicator_of_mem (by rcases hm1 with rfl|rfl <;> norm_num [lowSet]),
        coefficient_rhs_first _ _ _ _ hm1,differentialSquare_coefficients,differentialCube_coefficients,hfirst m hm1]
      ring
    · have hml:m∉lowSet := by simpa only [lowSet,mem_insert_iff,mem_singleton_iff,not_or] using
        (show m≠ -1 ∧ m≠0 ∧ m≠1 by tauto)
      rw [coefficients_low,indicator_of_notMem hml]
      change 0=(CircularMultiplier.weight ρ 1 m:ℂ)⁻¹*
        ((-1/2:ℂ)*mask {0} (differentialSquare hρ 1 r k) m-
          mask {-1,1} (differentialSquare hρ 1 r k) m+
          (-1/3:ℂ)*mask {-1,1} (differentialCube hρ 1 r k) m)
      simp only [mask_apply,indicator_of_notMem (show m∉({0}:Set ℤ) by simpa using hm0),
        indicator_of_notMem (show m∉({-1,1}:Set ℤ) by simpa using hm1),
        mul_zero,sub_zero,add_zero]

theorem actual_flux_tangency (r k : E)
    (hr : ∀m,coefficients (CircularMultiplier.weight ρ 1) r (-m)=
      star (coefficients (CircularMultiplier.weight ρ 1) r m))
    (hk : ∀m,coefficients (CircularMultiplier.weight ρ 1) k (-m)=
      star (coefficients (CircularMultiplier.weight ρ 1) k m))
    (hmass : (∫ θ in -Real.pi..Real.pi,profile (coefficients (CircularMultiplier.weight ρ 1) r) θ*
      (angular (coefficients (CircularMultiplier.weight ρ 1) k) θ).re)=0)
    (hfirst : (∫ θ in -Real.pi..Real.pi,
      ((profile (coefficients (CircularMultiplier.weight ρ 1) r) θ)^2*
        (angular (coefficients (CircularMultiplier.weight ρ 1) k) θ).re) • kernelCircle 1 θ)=0) :
    constraintDifferential hρ r k=0 := by
  have hf := WeightedWienerLaws.summable_norm_coefficients _ (one_le_weight hρ 1) r
  have hg := WeightedWienerLaws.summable_norm_coefficients _ (one_le_weight hρ 1) k
  have he := RadialFluxFourier.low_tangent_equations hf hg hr hk hmass hfirst
  exact low_differential_zero hρ r k he.1 he.2

end EulerLean.Patch.WienerFluxTangency
