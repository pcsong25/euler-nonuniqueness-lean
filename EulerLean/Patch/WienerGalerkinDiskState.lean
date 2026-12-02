/-
The literal centered unit-disk finite Galerkin state and its real-state
neighborhood geometry. Actual fixed-point bounds prove that the selected
area chart at zero is exactly the zero radial graph, hence the true unit
disk density. State distance is the actual product maximum norm. No initial
graph, disk identification or future confinement certificate is assumed.
-/
import EulerLean.Patch.WienerGalerkinCentroidRate

noncomputable section
namespace EulerLean.Patch.WienerGalerkinDiskState
open Set Metric WeightedWienerSpace WienerFiniteHighBand WienerProjections WienerCoupledGalerkin
open WienerRealGalerkinState WienerAreaChartGeometry
private local instance twoPiPositive : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2*Real.pi)
local notation "E" => Space ℤ

def diskState (N : ℕ) (b : Plane) : states N :=
  ⟨(b,0),by change WienerReality.reality (0:E)=0; exact WienerReality.realLinear.map_zero⟩

theorem diskState_center (N : ℕ) (b : Plane) : (diskState N b:State N).1=b := rfl
theorem diskState_shape (N : ℕ) (b : Plane) : ((diskState N b:State N).2:E)=0 := rfl

theorem dist_diskState (N : ℕ) (b : Plane) (a : states N) :
    dist a (diskState N b)=max ‖(a:State N).1-b‖ ‖((a:State N).2:E)‖ := by
  rw [Subtype.dist_eq,Prod.dist_eq]
  simp only [diskState,dist_eq_norm,sub_zero]
  rw [Submodule.norm_coe]

theorem closedBall_subset_neighborhood (N : ℕ) (b : Plane) {s r : ℝ} (hs : s<1/64) (hsr : s<r) :
    closedBall (diskState N b) s⊆neighborhood N b r := by
  intro a ha
  have hbound := mem_closedBall.mp ha
  rw [dist_diskState] at hbound
  refine ⟨(le_max_right _ _).trans_lt (hbound.trans_lt hs),?_⟩
  exact mem_ball_iff_norm.mpr ((le_max_left _ _).trans_lt (hbound.trans_lt hsr))

theorem coordinate_zero {ρ : ℝ} (hρ : 0≤ρ) : WienerAreaChart.coordinate hρ (0:E)=0 := by
  have hc := (WienerAreaChart.coordinate_spec hρ (0:E) (by norm_num)).1
  simpa only [norm_zero,mul_zero,norm_le_zero_iff] using hc

theorem radial_zero {ρ : ℝ} (hρ : 0≤ρ) : radialCoefficients hρ (0:E)=0 := by
  funext m
  simp only [radialCoefficients,coordinate_zero hρ,WienerRadialChart.shapeCoefficients,
    WienerLowChartStability.chart_zero,add_zero]
  simp [WeightedWienerSpace.coefficients]

theorem graph_zero {ρ : ℝ} (hρ : 0≤ρ) (N : ℕ) : graph hρ N (0:E)=0 := by
  rw [graph,map_zero,radial_zero hρ]

theorem profile_zero {ρ : ℝ} (hρ : 0≤ρ) (N : ℕ) :
    FourierRadialConstraints.profile (graph hρ N (0:E))=fun _ => 1 := by
  rw [graph_zero hρ N]
  funext t
  simp only [FourierRadialConstraints.profile,FourierAngularDerivative.angular]
  have hz : FourierReconstruction.reconstruct (0:ℤ→ℂ)=0 := by
    unfold FourierReconstruction.reconstruct
    have he (m : ℤ) : (0:ℂ) • (fourier m:C(𝕋,ℂ))=0 := by exact zero_smul ℂ _
    simp only [Pi.zero_apply]
    simpa only [he] using! (tsum_zero : (∑' _ : ℤ,(0:C(𝕋,ℂ)))=0)
  rw [hz]
  simp

theorem density_zero {ρ : ℝ} (hρ : 0≤ρ) (N : ℕ) :
    RadialAreaCentroid.density (FourierRadialConstraints.profile (graph hρ N (0:E)))=DiskDensity.density 1 := by
  rw [profile_zero hρ N]
  have he : RadialDomain.domain (fun _ => (1:ℝ))=ball (0:Plane) 1 := by
    ext x
    simp [RadialDomain.domain]
  simp only [RadialAreaCentroid.density,DiskDensity.density,he,one_pow,mul_one]

end EulerLean.Patch.WienerGalerkinDiskState
