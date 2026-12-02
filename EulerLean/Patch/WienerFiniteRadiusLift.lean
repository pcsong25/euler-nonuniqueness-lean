/-
Actual positive-radius lifts of finite physical Fourier bands. The
underlying path can remain in the radius-zero finite real state; each
moving-radius norm is computed from the SAME physical coefficients by a
genuine finite weighted lift. Restriction to radius zero recovers the
original finite projection. Summability, exact finite norm formulas and
reality are proved, not assigned. No trajectory or growth bound is assumed.
-/
import EulerLean.Patch.WienerMovingRadiusRate
import EulerLean.Patch.WienerGalerkinRadiusCompatibility

noncomputable section
namespace EulerLean.Patch.WienerFiniteRadiusLift
open Set WeightedWienerSpace WeightedWienerAlgebra CircularMultiplier WienerFiniteHighBand
open WienerRadiusRestriction WienerReality WienerMovingRadiusRate
local notation "E" => Space ℤ

def lift (ρ : ℝ) (N : ℕ) (g : E) : E :=
  ofCoefficients (weight_pos ρ 1) (truncate N (coefficients (weight 0 1) g))
    (truncate_summable ρ 1 N _)

theorem coefficients_lift (ρ : ℝ) (N : ℕ) (g : E) :
    coefficients (weight ρ 1) (lift ρ N g)=truncate N (coefficients (weight 0 1) g) :=
  coefficients_ofCoefficients _ _ _

theorem projection_lift (ρ : ℝ) (N : ℕ) (g : E) : projection N (lift ρ N g)=lift ρ N g := by
  apply coefficients_injective (weight_pos ρ 1)
  rw [coefficients_projection,coefficients_lift,truncate_idempotent]

theorem restriction_lift {ρ : ℝ} (hρ : 0≤ρ) (N : ℕ) (g : E) :
    radiusOperator hρ 1 (lift ρ N g)=projection N g := by
  apply coefficients_injective (weight_pos 0 1)
  rw [physical_coefficients_radiusOperator,coefficients_lift,coefficients_projection]

theorem lift_restriction {ρ : ℝ} (hρ : 0≤ρ) (N : ℕ) (g : E) :
    lift ρ N (radiusOperator hρ 1 g)=projection N g := by
  apply coefficients_injective (weight_pos ρ 1)
  rw [coefficients_lift,physical_coefficients_radiusOperator,coefficients_projection]

theorem projection_eq_of_range (N : ℕ) (g : (projection N).toLinearMap.range) : projection N (g:E)=g := by
  obtain ⟨h,hh⟩ := g.property
  have hh' : projection N h=(g:E) := hh
  rw [← hh']
  exact projection_idempotent N h

theorem lift_reality (ρ : ℝ) (N : ℕ) (g : E) (hg : reality g=g) :
    reality (lift ρ N g)=lift ρ N g := by
  have hs := truncate_reality N (coefficients_conjugate_symmetric (weight 0 1) (even_weight 0 1) g hg)
  apply coefficients_injective (weight_pos ρ 1)
  rw [coefficients_reality (weight ρ 1) (even_weight ρ 1),coefficients_lift]
  funext m
  change star (truncate N (coefficients (weight 0 1) g) (-m))=truncate N (coefficients (weight 0 1) g) m
  rw [hs,star_star]

theorem finite_weighted_sum (ρ : ℝ) (k N : ℕ) (f : ℤ → ℂ) :
    wienerNorm ρ k (truncate N f)=∑ m∈band N,weight ρ k m*‖f m‖ := by
  unfold wienerNorm
  have hz : ∀ m∉band N,weight ρ k m*‖truncate N f m‖=0 := by
    intro m hm
    simp only [truncate,indicator_of_notMem hm,norm_zero,mul_zero]
  rw [tsum_eq_sum hz]
  exact Finset.sum_congr rfl (fun m hm => by simp only [truncate,indicator_of_mem hm])

theorem norm_lift (ρ : ℝ) (N : ℕ) (g : E) :
    ‖lift ρ N g‖=energy (band N) ρ (coefficients (weight 0 1) g) := by
  rw [norm_eq_wienerNorm ρ 1,coefficients_lift,finite_weighted_sum]
  rfl

theorem higher_lift (ρ : ℝ) (k N : ℕ) (g : E) :
    Summable (fun m => weight ρ k m*‖coefficients (weight ρ 1) (lift ρ N g) m‖) ∧
      wienerNorm ρ k (coefficients (weight ρ 1) (lift ρ N g))=
        ∑ m∈band N,weight ρ k m*‖coefficients (weight 0 1) g m‖ := by
  rw [coefficients_lift]
  exact ⟨truncate_summable _ _ _ _,finite_weighted_sum _ _ _ _⟩

end EulerLean.Patch.WienerFiniteRadiusLift
