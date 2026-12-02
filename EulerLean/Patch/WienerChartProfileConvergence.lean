/-
Genuine C1 angular convergence of the SAME selected physical profiles,
source PDF86. Actual contraction-chart estimates give a uniform Lipschitz
bound for the original selected radial state, without choosing a new
chart. Uniform coefficient-state convergence thus yields uniform angular
function AND angular derivative convergence, after genuine weighted
summability. The limit radius is the literal positive periodic C1 source
profile. No limit time derivative or nonlinear contour equation is input.
-/
import EulerLean.Patch.WienerGalerkinLimitGeometry
import EulerLean.Patch.WienerTimeFourierLimit

noncomputable section
namespace EulerLean.Patch.WienerChartProfileConvergence
open Set Filter Metric WeightedWienerSpace WienerAreaChart WienerAreaChartGeometry
open CircularMultiplier FourierAngularDerivative
open scoped Topology
local notation "E" => Space ℤ

def radialState {ρ : ℝ} (hρ : 0≤ρ) (g : E) : E := shape hρ (coordinate hρ g)

theorem coefficients_radialState {ρ : ℝ} (hρ : 0≤ρ) (g : E) :
    coefficients (weight ρ 1) (radialState hρ g)=radialCoefficients hρ g := rfl

theorem radialState_difference {ρ : ℝ} (hρ : 0≤ρ) (g h : E)
    (hg : ‖g‖≤1/64) (hh : ‖h‖≤1/64) : ‖radialState hρ g-radialState hρ h‖≤3*‖g-h‖ := by
  have hG := coordinate_spec hρ g hg
  have hH := coordinate_spec hρ h hh
  have hb := shape_difference hρ (coordinate hρ g) (coordinate hρ h)
    (by linarith only [hG.1,hg]) (by linarith only [hH.1,hh])
  have hc := coordinate_difference hρ g h hg hh
  change ‖shape hρ (coordinate hρ g)-shape hρ (coordinate hρ h)‖≤_
  linarith only [hb,hc]

theorem uniform_radialState {α ι : Type*} {l : Filter ι} {ρ : ℝ} (hρ : 0≤ρ)
    {F : ι → α → E} {z : α → E}
    (hF : ∀ n a,‖F n a‖≤1/64) (hz : ∀ a,‖z a‖≤1/64)
    (hu : TendstoUniformly F z l) :
    TendstoUniformly (fun n a => radialState hρ (F n a)) (fun a => radialState hρ (z a)) l := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu (ε/3) (by positivity)] with n hn
  intro a
  have hb := radialState_difference hρ (z a) (F n a) (hz a) (hF n a)
  have hh : ‖z a-F n a‖<ε/3 := by simpa only [dist_eq_norm] using hn a
  rw [dist_eq_norm]
  linarith only [hb,hh]

theorem uniform_angular_C1 {α ι : Type*} {l : Filter ι} {ρ : ℝ} (hρ : 0≤ρ)
    {F : ι → α → E} {z : α → E}
    (hF : ∀ n a,‖F n a‖≤1/64) (hz : ∀ a,‖z a‖≤1/64)
    (hu : TendstoUniformly F z l) :
    (∀ a,ContDiff ℝ 1 (WienerRadialChart.radius hρ (coordinate hρ (z a))) ∧
      Function.Periodic (WienerRadialChart.radius hρ (coordinate hρ (z a))) (2*Real.pi) ∧
      ∀ θ,0<WienerRadialChart.radius hρ (coordinate hρ (z a)) θ) ∧
      TendstoUniformly (fun n (p:α×ℝ) => angular (radialCoefficients hρ (F n p.1)) p.2)
        (fun p => angular (radialCoefficients hρ (z p.1)) p.2) l ∧
      TendstoUniformly (fun n (p:α×ℝ) => deriv (angular (radialCoefficients hρ (F n p.1))) p.2)
        (fun p => deriv (angular (radialCoefficients hρ (z p.1))) p.2) l := by
  have hc := WienerTimeFourierLimit.uniform_angular_and_derivative hρ (uniform_radialState hρ hF hz hu)
  refine ⟨fun a => ⟨contDiff_one_radius hρ _,periodic_radius hρ _,radius_positive hρ _ (hz a)⟩,?_,?_⟩
  · simpa only [coefficients_radialState] using hc.2.1
  · simpa only [coefficients_radialState] using hc.2.2

end EulerLean.Patch.WienerChartProfileConvergence
