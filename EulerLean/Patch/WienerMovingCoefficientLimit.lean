/-
Pointwise moving-strip finite-sum recovery for the SAME Galerkin limit,
source PDF86--87. Actual physical-mode convergence and the retained
original finite-family kappa-v*t bounds supply every finite weighted sum.
The genuine bounded_coefficient_limit theorem then proves summability
BEFORE the limiting moving norm is bounded by BOTH growth and small cap.

The radius is literally kappa-v*t at each original closed time; no new
curve, subsequence, center or Fourier mode is chosen. Weighted coordinate
models are never silently identified and no restriction is inverted.
This is pointwise membership and a norm estimate only. Larger-radius
time continuity, Banach derivatives, an energy inequality and uniform
analytic continuation are not inferred from this finite-sum limit.
-/
import EulerLean.Patch.WienerSmallThresholdCommonCompactness
import EulerLean.Patch.WienerUniformRadiusLimit

noncomputable section
namespace EulerLean.Patch.WienerMovingCoefficientLimit
open Set Filter CircularMultiplier WeightedWienerSpace WienerCoupledGalerkin WienerRealGalerkinState
open WienerFiniteRadiusLift WienerFiniteRadiusLinear WienerTimeCompactness
open scoped Topology
local notation "E"=>Space ℤ

theorem moving_bound {κ v T M B eStop:ℝ} (γ:(N:ℕ)→ℝ→states N) (φ:ℕ→ℕ)
    {f:Time T→ℤ→ℂ}
    (hf:∀m,TendstoUniformly (fun n (t:Time T)=>coefficients (weight 0 1)
      ((γ (φ n) t:State (φ n)).2:E) m) (fun t=>f t m) atTop)
    (hMoving:∀N t,t∈Icc (0:ℝ) T→
      ‖lift (κ-v*t) N ((γ N t:State N).2:E)‖≤M+B*t)
    (hCap:∀N t,t∈Icc (0:ℝ) T→‖lift (κ-v*t) N ((γ N t:State N).2:E)‖≤eStop):
    ∀t:Time T,Summable (fun m=>weight (κ-v*t) 1 m*‖f t m‖) ∧
      wienerNorm (κ-v*t) 1 (f t)≤min (M+B*t) eStop:=by
  intro t
  let F:ℕ→E:=fun n=>lift (κ-v*t) (φ n) ((γ (φ n) t:State (φ n)).2:E)
  have hBound (n:ℕ):‖F n‖≤min (M+B*t) eStop:=
    le_min (hMoving (φ n) t t.property) (hCap (φ n) t t.property)
  have hCoeff (m:ℤ):Tendsto (fun n=>coefficients (weight (κ-v*t) 1) (F n) m)
      atTop (𝓝 (f t m)):=by
    have he (n:ℕ):coefficients (weight (κ-v*t) 1) (F n)=
        coefficients (weight 0 1) ((γ (φ n) t:State (φ n)).2:E):=by
      dsimp only [F]
      rw [coefficients_lift,←WienerFiniteHighBand.coefficients_projection 0 1 (φ n)
        ((γ (φ n) t:State (φ n)).2:E),projection_eq_of_range]
    simpa only [he] using (hf m).tendsto_at t
  exact WienerUniformRadiusLimit.bounded_coefficient_limit 1 hBound hCoeff

end EulerLean.Patch.WienerMovingCoefficientLimit
