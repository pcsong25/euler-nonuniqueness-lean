import EulerLean.Scales.ExteriorClockCosts
import EulerLean.Patch.StoppedHierarchySeparation

/-!
# Original fine-observer shape and patch coefficients

Source printed51: the original clock converts the Hessian weight with
receiving d_n squared into p_n to the fourth power. Replacing d_n by
the original core a_n keeps eta_n squared. Actual shape/variance bounds
and fields are not inputs or conclusions of this scalar identity.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyFineObserverCoefficients
open Scales

theorem weights {q L:ℝ} (hq:3≤q) (hL:Real.log 8≤L) {k n:ℕ} (hkn:k≤n):
    tau q L n*(d q L n)^2/R L k*(h L^beta q*R L n^(nu q-3))≤positionRatio q L n^4 ∧
    tau q L n*(a q L n)^2/R L k*(h L^beta q*R L n^(nu q-3))≤
      (eta q L n)^2*positionRatio q L n^4:=by
  have hClock:tau q L n*d q L n*(h L^beta q*R L n^(nu q-3))=positionRatio q L n^3:=by
    rw [ExteriorClockCosts.hessian_instantaneous_clock_eq hq,positionRatio_eq_rpow hq,mul_pow,
      ←Real.rpow_mul_natCast (R_pos L n).le]
    norm_num only [Nat.cast_ofNat]
    rw [show (2*alpha q)*(3:ℝ)=6*alpha q by ring]
    exact congrArg (fun z:ℝ=>z*R L n^(6*alpha q)) (Real.rpow_natCast (h L) 3)
  have hR:R L n≤R L k:=StoppedHierarchySeparation.radius_antitone
    (L_pos_of_log_eight_le hL).le hkn
  have hRatio:d q L n/R L k≤positionRatio q L n:=
    div_le_div_of_nonneg_left (d_pos q L n).le (R_pos L n) hR
  have hShape:tau q L n*(d q L n)^2/R L k*(h L^beta q*R L n^(nu q-3))≤positionRatio q L n^4:=by
    calc
      _=(d q L n/R L k)*positionRatio q L n^3:=by rw [←hClock];ring
      _≤positionRatio q L n*positionRatio q L n^3:=
        mul_le_mul_of_nonneg_right hRatio (pow_nonneg (positionRatio_pos q L n).le 3)
      _=positionRatio q L n^4:=by ring
  refine ⟨hShape,?_⟩
  calc
    _=(eta q L n)^2*(tau q L n*(d q L n)^2/R L k*(h L^beta q*R L n^(nu q-3))):=by
      dsimp only [a]
      ring
    _≤(eta q L n)^2*positionRatio q L n^4:=mul_le_mul_of_nonneg_left hShape (sq_nonneg _)

end EulerLean.Patch.HierarchyFineObserverCoefficients
