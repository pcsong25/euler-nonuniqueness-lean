/-
Uniform geometric bounds for the SAME selected area-chart radius. The true
weighted coefficient norm controls both the reconstructed profile and its
actual angular derivative, after genuine summability. The original chart
fixed-point bound supplies the small radial-state norm; the primary mean
value theorem gives a global real-angle Lipschitz bound. No radius bound,
assigned angular differential, curve or transport is assumed as an oracle.
-/
import EulerLean.Patch.WienerJointRadius
import EulerLean.Patch.RadialAngularVelocity

noncomputable section
namespace EulerLean.Patch.WienerRadiusGeometry
open Set Euler CircularMultiplier WeightedWienerSpace WienerProjections WienerAreaChart
open WienerChartProfileConvergence FourierAngularDerivative FourierAnalyticTail
open scoped Topology
local notation "E" => Space ℤ

theorem norm_radialState {ρ:ℝ} (hρ:0≤ρ) (g:E) (hg:‖g‖≤1/64) :
    ‖radialState hρ g‖≤1/8 := by
  have hc := coordinate_spec hρ g hg
  exact (shape_bounds hρ (coordinate hρ g) (by linarith only [hc.1,hg])).2

theorem radius_bounds {ρ:ℝ} (hρ:0≤ρ) (g:E) (hg:‖g‖≤1/64) (θ:ℝ) :
    (1:ℝ)/2≤WienerRadialChart.radius hρ (coordinate hρ g) θ ∧
      WienerRadialChart.radius hρ (coordinate hρ g) θ≤2 := by
  have hh := (coefficient_C1_bounds hρ (radialState hρ g) θ).2.1
  have hs := norm_radialState hρ g hg
  have ha := (Complex.abs_re_le_norm
    (angular (coefficients (weight ρ 1) (radialState hρ g)) θ)).trans (hh.trans hs)
  rw [WienerJointRadius.radius_eq_reconstruction]
  constructor <;> linarith [neg_abs_le (angular (coefficients (weight ρ 1) (radialState hρ g)) θ).re,
    le_abs_self (angular (coefficients (weight ρ 1) (radialState hρ g)) θ).re]

theorem derivative_bound {ρ:ℝ} (hρ:0≤ρ) (g:E) (hg:‖g‖≤1/64) (θ:ℝ) :
    |deriv (WienerRadialChart.radius hρ (coordinate hρ g)) θ|≤1/8 := by
  have hc := coefficient_C1_bounds hρ (radialState hρ g) θ
  have he : WienerRadialChart.radius hρ (coordinate hρ g)=
      fun a=>1+(angular (coefficients (weight ρ 1) (radialState hρ g)) a).re := by
    funext a
    exact WienerJointRadius.radius_eq_reconstruction hρ g a
  have hj := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hc.1.differentiable (by norm_num) θ).hasDerivAt
  have hd : deriv (WienerRadialChart.radius hρ (coordinate hρ g)) θ=
      (deriv (angular (coefficients (weight ρ 1) (radialState hρ g))) θ).re := by
    rw [he]
    exact hj.const_add 1 |>.deriv
  rw [hd]
  exact (Complex.abs_re_le_norm _).trans (hc.2.2.trans (norm_radialState hρ g hg))

theorem radius_lipschitz {ρ:ℝ} (hρ:0≤ρ) (g:E) (hg:‖g‖≤1/64) (a b:ℝ) :
    |WienerRadialChart.radius hρ (coordinate hρ g) a-
      WienerRadialChart.radius hρ (coordinate hρ g) b|≤|a-b| := by
  have hLip : LipschitzWith 1 (WienerRadialChart.radius hρ (coordinate hρ g)) :=
    lipschitzWith_of_nnnorm_deriv_le
      ((WienerAreaChartGeometry.contDiff_one_radius hρ g).differentiable (by norm_num))
      (fun θ=>by exact_mod_cast (show ‖deriv (WienerRadialChart.radius hρ (coordinate hρ g)) θ‖≤(1:ℝ) from
        (by simpa only [Real.norm_eq_abs] using (derivative_bound hρ g hg θ).trans (by norm_num))))
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hLip.dist_le_mul a b

end EulerLean.Patch.WienerRadiusGeometry
