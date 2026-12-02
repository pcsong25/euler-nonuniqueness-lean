/-
Static overlap identification of actual physical radial patches.
The same positive physical scale is kept, while the centers may initially
differ. Genuine weighted integrability and the literal probability first
moments are DERIVED from the selected real/high charts before AE equality
of the physical densities identifies the centers. Only then does actual
gauge/Fourier/high-area injectivity identify the physical graph modes.
For the same analytic radius this is literal equality of both center and
chart. No center/graph/support/transport or dynamic equality is assumed.
This is the static overlap step in source PDF86--87, not continuation.
-/
import EulerLean.Patch.WienerDensityInjectivity
import EulerLean.Patch.WienerPhysicalCentroid

noncomputable section
namespace EulerLean.Patch.WienerPhysicalProfileIdentification
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace WienerProjections
local notation "E"=>Space ℤ

theorem center_and_coefficients_eq {ρ σ η:ℝ} (hρ:0≤ρ) (hσ:0≤σ) (hη:0<η)
    (b c:Plane) (g h:E) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:low g=0) (hhl:low h=0) (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    (hEq:TranslatedRadialDensityPath.density η b
      (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g))=ᵐ[volume]
      TranslatedRadialDensityPath.density η c
      (WienerRadialChart.radius hσ (WienerAreaChart.coordinate hσ h))):
    b=c ∧ coefficients (weight ρ 1) g=coefficients (weight σ 1) h := by
  have hG:=WienerPhysicalCentroid.centroid hρ hη g hg hgl hgr b
  have hH:=WienerPhysicalCentroid.centroid hσ hη h hh hhl hhr c
  have hMoment:(∫x:Plane,TranslatedRadialDensityPath.density η b
      (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g)) x • x)=
      ∫x:Plane,TranslatedRadialDensityPath.density η c
      (WienerRadialChart.radius hσ (WienerAreaChart.coordinate hσ h)) x • x:=
    integral_congr_ae (hEq.mono (fun x hx=>congrArg (fun r:ℝ=>r • x) hx))
  have hb:b=c:=hG.2.symm.trans (hMoment.trans hH.2)
  refine ⟨hb,?_⟩
  rw [hb] at hEq
  exact WienerDensityInjectivity.physical_coefficients_eq_of_translated_density_ae
    hρ hσ hη c g h hg hh hgl hhl hgr hhr hEq

theorem center_and_chart_eq {ρ η:ℝ} (hρ:0≤ρ) (hη:0<η)
    (b c:Plane) (g h:E) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:low g=0) (hhl:low h=0) (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    (hEq:TranslatedRadialDensityPath.density η b
      (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g))=ᵐ[volume]
      TranslatedRadialDensityPath.density η c
      (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ h))):b=c ∧ g=h := by
  have hh':=center_and_coefficients_eq hρ hρ hη b c g h hg hh hgl hhl hgr hhr hEq
  exact ⟨hh'.1,WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1) hh'.2⟩

end EulerLean.Patch.WienerPhysicalProfileIdentification
