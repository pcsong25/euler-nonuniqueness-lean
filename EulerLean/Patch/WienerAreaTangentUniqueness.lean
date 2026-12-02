/-
Actual infinitesimal reconstruction from the source radial constraints.
The low equations are literally (7.14), and the high variable is the high
part of r+r*r/2. Their genuine derivatives determine a tangent uniquely
when ||r||<=1/8. This is an actual bounded-Wiener calculus statement.
It does NOT assume or prove that a physical velocity is tangent: that
requires the still-separate divergence-free flux and actual-centroid
identities before it can identify the contour normal velocity.
-/
import EulerLean.Patch.WienerLocalC1Evolution

noncomputable section
namespace EulerLean.Patch.WienerAreaTangentUniqueness
open Set Filter WeightedWienerSpace WienerProjections WienerLowChart WienerAreaChartAnalytic
open scoped Topology
local notation "E" => Space ℤ
variable {ρ : ℝ} (hρ : 0≤ρ)

def physicalArea (r : E) : E := r+(1/2:ℂ) • square hρ 1 r
def areaDifferential (r : E) : E →L[ℂ] E := 1+productOperator hρ 1 r
def lowConstraint (r : E) : E := low r-WienerLowChartAnalytic.polynomial hρ 1 r
def constraintDifferential (r : E) : E →L[ℂ] E := low-WienerLowChartAnalytic.differential hρ 1 r

theorem product_comm (r z : E) : productOperator hρ 1 r z=productOperator hρ 1 z r :=
  WeightedWienerLaws.multiply_comm (CircularMultiplier.weight ρ 1) (one_le_weight hρ 1)
    (weight_submultiplicative hρ 1) r z

theorem hasFDerivAt_physicalArea (r : E) : HasFDerivAt (physicalArea hρ) (areaDifferential hρ r) r := by
  have hh := (hasFDerivAt_id r).add ((WienerLowChartAnalytic.hasFDerivAt_square hρ 1 r).const_smul (1/2:ℂ))
  have he : (ContinuousLinearMap.id ℂ E)+(1/2:ℂ) • WienerLowChartAnalytic.differentialSquare hρ 1 r=
      areaDifferential hρ r := by
    apply ContinuousLinearMap.ext
    intro z
    change z+(1/2:ℂ) • (productOperator hρ 1 r z+productOperator hρ 1 z r)=z+productOperator hρ 1 r z
    rw [product_comm hρ z r]
    module
  rw [he] at hh
  exact hh

theorem hasFDerivAt_lowConstraint (r : E) :
    HasFDerivAt (lowConstraint hρ) (constraintDifferential hρ r) r :=
  low.hasFDerivAt.sub (WienerLowChartAnalytic.hasFDerivAt_polynomial hρ 1 r)

theorem tangent_eq_zero (r z : E) (hr : ‖r‖≤1/8)
    (hlo : constraintDifferential hρ r z=0) (hhi : high (areaDifferential hρ r z)=0) : z=0 := by
  have hlo' : low z=WienerLowChartAnalytic.differential hρ 1 r z := sub_eq_zero.mp hlo
  have hhi' : high z= -high (productOperator hρ 1 r z) := by
    change high (z+productOperator hρ 1 r z)=0 at hhi
    rw [map_add] at hhi
    exact eq_neg_of_add_eq_zero_left hhi
  have hL : ‖low z‖≤(3*‖r‖+‖r‖^2)*‖z‖ := by
    rw [hlo']
    exact ((WienerLowChartAnalytic.differential hρ 1 r).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (WienerLowChartAnalytic.norm_differential_le hρ 1 r) (norm_nonneg z))
  have hH : ‖high z‖≤‖r‖*‖z‖ := by
    rw [hhi',norm_neg]
    exact (WienerAreaChart.norm_high_le _).trans (norm_product_le hρ 1 r z)
  have hn := norm_add_le (low z) (high z)
  rw [low_add_high] at hn
  have hsq : ‖r‖^2≤(1/64:ℝ) := by nlinarith only [hr,norm_nonneg r]
  have hc : (3*‖r‖+‖r‖^2)+‖r‖≤(33/64:ℝ) := by linarith only [hr,hsq]
  have hb := mul_le_mul_of_nonneg_right hc (norm_nonneg z)
  have hz : ‖z‖=0 := by nlinarith only [hn,hL,hH,hb,norm_nonneg z]
  exact norm_eq_zero.mp hz

theorem tangent_unique (r z w : E) (hr : ‖r‖≤1/8)
    (hlo : constraintDifferential hρ r z=constraintDifferential hρ r w)
    (hhi : high (areaDifferential hρ r z)=high (areaDifferential hρ r w)) : z=w := by
  apply sub_eq_zero.mp
  apply tangent_eq_zero hρ r (z-w) hr
  · rw [map_sub,hlo,sub_self]
  · rw [map_sub,map_sub,hhi,sub_self]

theorem lowConstraint_radialState (g : E) (hg : ‖g‖≤1/64) (hh : low g=0) :
    lowConstraint hρ (WienerChartProfileConvergence.radialState hρ g)=0 := by
  let v := WienerAreaChart.coordinate hρ g
  have hv : ‖v‖≤1/16 := by
    have hc := (WienerAreaChart.coordinate_spec hρ g hg).1
    dsimp only [v]
    linarith only [hc,hg]
  have hc := WienerLowChartStability.chart_spec hρ 1 v hv
  have hl := WienerAreaChart.coordinate_low hρ g hg hh
  change low (v+WienerLowChartStability.chart hρ 1 v)-
    WienerLowChartAnalytic.polynomial hρ 1 (v+WienerLowChartStability.chart hρ 1 v)=0
  rw [map_add,show low v=0 from hl,zero_add,hc.2.1]
  change WienerLowChartStability.chart hρ 1 v-phi hρ 1 v (WienerLowChartStability.chart hρ 1 v)=0
  rw [hc.2.2.1,sub_self]

theorem highArea_radialState (g : E) (hg : ‖g‖≤1/64) (hh : low g=0) :
    high (physicalArea hρ (WienerChartProfileConvergence.radialState hρ g))=g :=
  WienerAreaChart.high_area hρ g hg hh

theorem actual_chart_tangent {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) (hs : ‖f t‖<1/64) (hh : ∀ s,low (f s)=0) :
    let r := WienerChartProfileConvergence.radialState hρ (f t)
    let k := shapeDifferential hρ (WienerAreaChart.coordinate hρ (f t))
      (fderiv ℂ (WienerAreaChart.coordinate hρ) (f t) f')
    constraintDifferential hρ r k=0 ∧ high (areaDifferential hρ r k)=f' := by
  let r := WienerChartProfileConvergence.radialState hρ (f t)
  let k := shapeDifferential hρ (WienerAreaChart.coordinate hρ (f t))
    (fderiv ℂ (WienerAreaChart.coordinate hρ) (f t) f')
  have hR := WienerAreaChartAnalytic.hasDerivAt_radialState hρ hf hs
  have hn : ∀ᶠ s in 𝓝 t,‖f s‖≤1/64 :=
    ((isOpen_lt continuous_norm continuous_const).mem_nhds hs |> hf.continuousAt.tendsto.eventually).mono
      (fun _ h => h.le)
  have hL := ((hasFDerivAt_lowConstraint hρ r).restrictScalars ℝ).comp_hasDerivAt t hR
  have hLgerm : (fun s => lowConstraint hρ (WienerChartProfileConvergence.radialState hρ (f s))) =ᶠ[𝓝 t]
      (fun _ => (0:E)) := hn.mono (fun s h => lowConstraint_radialState hρ (f s) h (hh s))
  have hLzero : constraintDifferential hρ r k=0 := by
    have hz := (hasDerivAt_const t (0:E)).congr_of_eventuallyEq hLgerm
    exact hL.unique hz
  have hA := ((hasFDerivAt_physicalArea hρ r).restrictScalars ℝ).comp_hasDerivAt t hR
  have hH := (high.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hA
  have hHgerm : (fun s => high (physicalArea hρ (WienerChartProfileConvergence.radialState hρ (f s)))) =ᶠ[𝓝 t] f :=
    hn.mono (fun s h => highArea_radialState hρ (f s) h (hh s))
  have hHtrue := hf.congr_of_eventuallyEq hHgerm
  exact ⟨hLzero,hH.unique hHtrue⟩

end EulerLean.Patch.WienerAreaTangentUniqueness
