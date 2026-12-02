/-
Actual local infinite coefficient/centroid evolution from exterior data,
source PDF85-86. A positive common horizon is chosen before all finite
cutoffs. Genuine finite REAL coupled solutions, common compactness and
actual nonlinear derivative convergence construct the limit. Its SAME
selected radial profile is positive periodic C1, with genuine probability
mass and centroid zero; all coefficient and centroid time derivatives
are proved on the open interval with the original eta^2 clock.
No curve, mean, compactness, forcing, derivative or evolution oracle is
an input. This is not yet time differentiation of the nonlinear radial
chart, physical contour transport, identification with the given patch,
or the full uniform deformation/relative-patch Lemma3.4.
-/
import EulerLean.Patch.WienerGalerkinTimeDynamics

noncomputable section
namespace EulerLean.Patch.WienerLocalCoefficientEvolution
open Set Filter Metric MeasureTheory Euler CircularMultiplier WeightedWienerSpace WienerProjections
open WienerGalerkinLimitGeometry WienerTimeCompactness WienerGalerkinActualRhsLimit WienerGalerkinTimeDynamics
open scoped Topology BoundedContinuousFunction
local notation "E" => Space ℤ

def radius (g : E) : ℝ → ℝ := WienerRadialChart.radius (by norm_num : (0:ℝ)≤0)
  (WienerAreaChart.coordinate (by norm_num : (0:ℝ)≤0) g)
def density (g : E) : Plane → ℝ := RadialAreaCentroid.density (radius g)

theorem exists_local_evolution (ε : ℝ) {P : ℝ} (hP : 0<P)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 P ×ˢ S))
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η : ℝ} (hr : 0<r) (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈Metric.closedBall b r,Metric.closedBall c R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) :
    ∃ (T : ℝ) (hT : 0<T),η^2*T≤P ∧ ∃ z : Time T →ᵇ E,∃ c : Time T →ᵇ Plane,
      let g (t : Time T) := toBase (by norm_num : (0:ℝ)≤1/64) (z t)
      Continuous g ∧ g ⟨0,le_rfl,hT.le⟩=0 ∧ c ⟨0,le_rfl,hT.le⟩=b ∧
      (∀ t,WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/64 ∧
        coefficients (weight 0 1) (g t)=coefficients (weight (1/64) 2) (z t) ∧
        Summable (fun m => weight 0 2 m*‖coefficients (weight 0 1) (g t) m‖)) ∧
      (∀ t,ContDiff ℝ 1 (radius (g t)) ∧ Function.Periodic (radius (g t)) (2*Real.pi) ∧
        (∀ θ,0<radius (g t) θ) ∧ Integrable (density (g t)) volume ∧ (∫ y,density (g t) y)=1 ∧
        Integrable (fun y:Plane => density (g t) y • y) volume ∧ (∫ y:Plane,density (g t) y • y)=0) ∧
      ∀ t (ht : t∈Ioo (0:ℝ) T),
        (∀ m,HasDerivAt (extension hT.le (fun s:Time T => coefficients (weight (1/64) 2) (z s) m))
          (modeField (by norm_num : (0:ℝ)≤1/64) η ε V z c m ⟨t,Ioo_subset_Icc_self ht⟩) t) ∧
        HasDerivAt (extension hT.le (c:Time T → Plane))
          (centerField (by norm_num : (0:ℝ)≤1/64) η V z c ⟨t,Ioo_subset_Icc_self ht⟩) t := by
  obtain ⟨T,hT,hTP,γ,hγ,z,c,φ,hφ,_,_,hshape,hcenter⟩ :=
    WienerGalerkinCommonCompactness.exists_common_subsequence ε hP hS hconv hV hDV hdiv hcurl
      hr hR hA0 hballs hA hη hηR
  have hzero (N : ℕ) := (hγ N).1
  have hdata (N : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) T) := (hγ N).2.2 t ht
  have hgeom := limit_geometry (by norm_num : (0:ℝ)≤1/64) (by norm_num : (1/64:ℝ)<1/32)
    hT.le γ φ b hzero (fun N t ht => (hdata N t ht).2.1.le) hshape
  have hc0 : c ⟨0,le_rfl,hT.le⟩=b := by
    have hh := hcenter.tendsto_at (⟨0,le_rfl,hT.le⟩:Time T)
    have hh' : Tendsto (fun _ : ℕ => b) atTop (𝓝 (c ⟨0,le_rfl,hT.le⟩)) := by
      simpa only [hzero,WienerGalerkinDiskState.diskState_center] using hh
    exact tendsto_nhds_unique hh' tendsto_const_nhds
  have hd := actual_limit_derivatives (by norm_num : (0:ℝ)≤1/64) (by norm_num : (1/64:ℝ)<1/32)
    hT.le ε hS hconv hDV hdiv hcurl hR hA0 hballs hA hη hηR hTP γ hzero
    (fun N t ht => ⟨(hdata N t ht).2.1.le,(hdata N t ht).2.2.le⟩)
    (fun N t ht => (hdata N t ht).1) z c φ hφ hshape hcenter
  refine ⟨T,hT,hTP,z,c,hgeom.1,hgeom.2.2,hc0,?_,?_,hd⟩
  · intro t
    exact ⟨(hgeom.2.1 t).1,(hgeom.2.1 t).2.1,(hgeom.2.1 t).2.2,
      physical_coefficients (by norm_num : (0:ℝ)≤1/64) _,(second_order_toBase (by norm_num : (0:ℝ)≤1/64) _).1⟩
  · intro t
    have hp := hgeom.2.1 t
    have hmass := WienerAreaChartGeometry.unit_mass (by norm_num : (0:ℝ)≤0) _ hp.2.2 hp.2.1 hp.1
    have hcentered := WienerAreaChartGeometry.centered (by norm_num : (0:ℝ)≤0) _ hp.2.2 hp.2.1 hp.1
    exact ⟨WienerAreaChartGeometry.contDiff_one_radius (by norm_num : (0:ℝ)≤0) _,
      WienerAreaChartGeometry.periodic_radius (by norm_num : (0:ℝ)≤0) _,
      WienerAreaChartGeometry.radius_positive (by norm_num : (0:ℝ)≤0) _ hp.2.2,
      hmass.1,hmass.2,hcentered.1,hcentered.2⟩

end EulerLean.Patch.WienerLocalCoefficientEvolution
