/-
True closed weighted bounds under coefficient limits at varying larger
strips, source PDF86--87 endpoint continuation. Each original weighted
sum constructs a genuine state before its restriction to the endpoint
strip. The primary finite-sum limit then recovers endpoint summability
and its ORIGINAL cap. No convergence in the stronger norm, inverse
restriction, or endpoint membership is assumed. Applies directly to
actual corrected arrays, so the signed inverse-forcing cancellation
is retained instead of replacing Q by separate triangle bounds.
-/
import EulerLean.Patch.WienerUniformRadiusLimit

noncomputable section
namespace EulerLean.Patch.WienerVaryingRadiusClosedBound
open Set Filter CircularMultiplier WeightedWienerSpace WienerRadiusRestriction
open scoped Topology
local notation "E"=>Space ℤ

theorem limit_bound {κ M:ℝ} {σ:ℕ→ℝ} (k:ℕ) {f:ℕ→ℤ→ℂ} {F:ℤ→ℂ}
    (hκ:∀n,κ≤σ n)
    (hSum:∀n,Summable (fun m=>weight (σ n) k m*‖f n m‖))
    (hBound:∀n,wienerNorm (σ n) k (f n)≤M)
    (hCoeff:∀m:ℤ,Tendsto (fun n=>f n m) atTop (𝓝 (F m))):
    Summable (fun m=>weight κ k m*‖F m‖) ∧ wienerNorm κ k F≤M:=by
  let G:ℕ→E:=fun n=>ofCoefficients (weight_pos (σ n) k) (f n) (hSum n)
  have hG (n:ℕ):coefficients (weight (σ n) k) (G n)=f n:=
    coefficients_ofCoefficients (weight_pos (σ n) k) _ _
  let H:ℕ→E:=fun n=>radiusOperator (hκ n) k (G n)
  have hH (n:ℕ):coefficients (weight κ k) (H n)=f n:=by
    rw [physical_coefficients_radiusOperator,hG]
  have hNorm (n:ℕ):‖H n‖≤M:=by
    have hGNorm:‖G n‖=wienerNorm (σ n) k (f n):=by rw [norm_eq_wienerNorm,hG]
    have hContract:‖H n‖≤‖G n‖:=norm_restrict_le (weight_pos κ k) (weight_pos (σ n) k)
      (weight_mono (hκ n) k) (G n)
    exact hContract.trans (hGNorm.le.trans (hBound n))
  exact WienerUniformRadiusLimit.bounded_coefficient_limit k hNorm
    (by simpa only [hH] using hCoeff)

end EulerLean.Patch.WienerVaryingRadiusClosedBound
