/-
The literal initially translated disk has zero INTRINSIC area-graph modes,
source PDF26 and PDF87. The actual zero radial chart represents the density
by genuine AE equality; profile uniqueness then identifies the intrinsic
selector, independently of the analytic radius and of the disk center.
Coefficient injectivity gives the zero stored state for any actual state
with those same modes. No initial graph or initial difference is assigned.
-/
import EulerLean.Patch.WienerInitialPrefix

noncomputable section
namespace EulerLean.Patch.WienerInitialDiskCoefficients
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier
open scoped Topology
local notation "E"=>Space ℤ

theorem modes_zero {η:ℝ} (hη:0<η) {ν:Plane→ℝ} {b:Plane}
    (hDisk:ν=ᵐ[volume] fun x=>DiskDensity.density η (x-b)):
    WienerIntrinsicProfile.modes η ν=0:=by
  have hReal:WienerReality.reality (0:E)=0:=map_zero WienerReality.realLinear
  have hProfile:ν=ᵐ[volume] WienerSlowPhysicalEvolution.initialDensity (le_refl (0:ℝ)) η b (0:E):=by
    rw [WienerInitialPrefix.density_zero le_rfl hη b]
    exact hDisk
  have hRep:WienerIntrinsicProfile.Represents η ν 0 b (0:E):=
    ⟨le_rfl,by simp,by simp,hReal,hProfile⟩
  have hZero:coefficients (weight 0 1) (0:E)=0:=by
    funext m
    exact map_zero (coefficientCLM (weight 0 1) m)
  exact (WienerIntrinsicProfile.modes_eq hη hRep).trans hZero

theorem state_eq_zero {ρ η:ℝ} (hη:0<η) {ν:Plane→ℝ} {b:Plane} {g:E}
    (hDisk:ν=ᵐ[volume] fun x=>DiskDensity.density η (x-b))
    (hModes:coefficients (weight ρ 1) g=WienerIntrinsicProfile.modes η ν):g=0:=by
  apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
  have hZero:coefficients (weight ρ 1) (0:E)=0:=by
    funext m
    exact map_zero (coefficientCLM (weight ρ 1) m)
  rw [hZero]
  exact hModes.trans (modes_zero hη hDisk)

end EulerLean.Patch.WienerInitialDiskCoefficients
