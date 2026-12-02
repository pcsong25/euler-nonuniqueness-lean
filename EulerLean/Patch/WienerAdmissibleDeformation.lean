/-
Absolute source deformation from actual uniform admissibility, source
PDF27 (3.16), PDF87. The actual available-radius state supplied by each
admissible physical patch has a genuine weighted sum. Intrinsic profile
uniqueness identifies its downward restriction with the SAME provided
base-radius state before comparing area-chart coefficients. A fixed
kappa/2 gap then gives the smaller-strip order2 sum and its linear bound.
The FULL area graph has a genuine smaller-strip sum and norm at most
11/8 times the original large-strip cap, hence at most1/16. Real/high/base
smallness and actual AE physical profile equality are derived as well.
No higher-radius path, reverse restriction, order2-smallness, local growth,
coefficient ODE, analytic lifetime or deformation bound is supplied.
-/
import EulerLean.Patch.WienerAdmissiblePrefix
import EulerLean.Patch.WienerAreaChartRegularity
import EulerLean.Patch.WienerDerivativeGain

noncomputable section
namespace EulerLean.Patch.WienerAdmissibleDeformation
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerRadiusRestriction WienerChartRadiusCompatibility WienerAreaChartGeometry
open scoped Topology
local notation "E"=>Space ℤ

theorem bounds {H η ε κ Λ J Q₀ L ρ:ℝ} (hρ:0≤ρ) (hη:0<η) (hκ:0<κ)
    (hCap:J*η^2≤1/1024) {V:ℝ→Plane→Plane} {μ:ℝ→Plane→ℝ}
    (hAd:∀t∈Icc (0:ℝ) H,WienerAdmissiblePrefix.AdmissibleAt η ε κ Λ (J*η^2) Q₀ L V μ t)
    (hRange:∀t∈Icc (0:ℝ) H,ρ≤κ/2-Λ*t)
    (g:Icc (0:ℝ) H→E)
    (hModes:∀t:Icc (0:ℝ) H,coefficients (weight ρ 1) (g t)=WienerIntrinsicProfile.modes η (μ t)):
    ∀t:Icc (0:ℝ) H,WienerReality.reality (g t)=g t ∧ WienerProjections.low (g t)=0 ∧
      ‖g t‖≤J*η^2 ∧
      μ t=ᵐ[volume] WienerSlowPhysicalEvolution.initialDensity hρ η
        (MaterialDiskForcingTime.firstMoment μ t) (g t) ∧
      Summable (fun m=>weight (κ-Λ*t) 1 m*‖coefficients (weight ρ 1) (g t) m‖) ∧
      wienerNorm (κ-Λ*t) 1 (coefficients (weight ρ 1) (g t))≤J*η^2 ∧
      Summable (fun m=>weight (κ/2-Λ*t) 2 m*‖coefficients (weight ρ 1) (g t) m‖) ∧
      wienerNorm (κ/2-Λ*t) 2 (coefficients (weight ρ 1) (g t))≤(1+2/κ)*J*η^2 ∧
      Summable (fun m=>weight (κ/2-Λ*t) 1 m*‖areaCoefficients hρ (g t) m‖) ∧
      wienerNorm (κ/2-Λ*t) 1 (areaCoefficients hρ (g t))≤(11/8:ℝ)*J*η^2 ∧
      wienerNorm (κ/2-Λ*t) 1 (areaCoefficients hρ (g t))≤1/16:=by
  intro t
  obtain ⟨hσ,G,hGN,hReal,hHigh,hProfile,_⟩:=hAd t t.property
  have hSmall:‖G‖≤1/64:=hGN.trans (hCap.trans (by norm_num))
  have hRep:WienerIntrinsicProfile.Represents η (μ t) (κ-Λ*t)
      (MaterialDiskForcingTime.firstMoment μ t) G:=⟨hσ,hSmall,hHigh,hReal,hProfile⟩
  have hPhysical:coefficients (weight ρ 1) (g t)=coefficients (weight (κ-Λ*t) 1) G:=
    (hModes t).trans (WienerIntrinsicProfile.modes_eq hη hRep)
  have hGap:κ/2-Λ*t<κ-Λ*t:=by linarith only [hκ]
  have hrσ:ρ≤κ-Λ*t:=(hRange t t.property).trans hGap.le
  have hDown:radiusOperator hrσ 1 G=g t:=by
    apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
    rw [physical_coefficients_radiusOperator,hPhysical]
  have hgReal:WienerReality.reality (g t)=g t:=by
    simpa only [hDown] using preserves_reality hrσ G hReal
  have hgHigh:WienerProjections.low (g t)=0:=by
    simpa only [hDown] using preserves_high hrσ G hHigh
  have hgNorm:‖g t‖≤J*η^2:=by
    rw [←hDown]
    exact (norm_radius_le hrσ G).trans hGN
  have hBaseProfile:μ t=ᵐ[volume] WienerSlowPhysicalEvolution.initialDensity hρ η
      (MaterialDiskForcingTime.firstMoment μ t) (g t):=by
    have he:=WienerSlowPhysicalEvolution.initialDensity_radius hρ hσ hrσ η
      (MaterialDiskForcingTime.firstMoment μ t) G hSmall
    rw [hDown] at he
    exact hProfile.trans (Eventually.of_forall (fun x=>congrFun he.symm x))
  have hSum:Summable (fun m=>weight (κ-Λ*t) 1 m*‖coefficients (weight ρ 1) (g t) m‖):=by
    rw [hPhysical]
    exact summable_coefficients (weight_pos (κ-Λ*t) 1) G
  have hNorm:wienerNorm (κ-Λ*t) 1 (coefficients (weight ρ 1) (g t))≤J*η^2:=by
    rw [hPhysical,←norm_eq_wienerNorm]
    exact hGN
  have hGain:=WienerDerivativeGain.weighted_bound hGap 1 hSum
  have hGainConst:WienerDerivativeGain.gainConstant (κ/2-Λ*t) (κ-Λ*t)=1+2/κ:=by
    unfold WienerDerivativeGain.gainConstant
    rw [show (κ-Λ*t)-(κ/2-Λ*t)=κ/2 from by ring]
    field_simp
  rw [hGainConst] at hGain
  have hG2:wienerNorm (κ/2-Λ*t) 2 (coefficients (weight ρ 1) (g t))≤(1+2/κ)*J*η^2:=
    hGain.2.trans ((mul_le_mul_of_nonneg_left hNorm (by positivity)).trans_eq (by ring))
  have hArea:=WienerAreaChartRegularity.area_first_order hσ G hSmall hHigh
  have hAreaEq:=physical_area_coefficients hρ hσ hrσ G hSmall
  rw [hDown] at hAreaEq
  rw [←hAreaEq] at hArea
  have hAreaTerm (m:ℤ):weight (κ/2-Λ*t) 1 m*‖areaCoefficients hρ (g t) m‖≤
      weight (κ-Λ*t) 1 m*‖areaCoefficients hρ (g t) m‖:=
    mul_le_mul_of_nonneg_right (weight_mono hGap.le 1 m) (norm_nonneg _)
  have hAreaSum:=hArea.1.of_nonneg_of_le
    (fun m=>mul_nonneg (weight_pos (κ/2-Λ*t) 1 m).le (norm_nonneg _)) hAreaTerm
  have hAreaNorm:wienerNorm (κ/2-Λ*t) 1 (areaCoefficients hρ (g t))≤(11/8:ℝ)*J*η^2:=by
    have hMono: wienerNorm (κ/2-Λ*t) 1 (areaCoefficients hρ (g t))≤
        wienerNorm (κ-Λ*t) 1 (areaCoefficients hρ (g t)):=
      Summable.tsum_le_tsum hAreaTerm hAreaSum hArea.1
    have hAreaN:=hMono.trans hArea.2.1
    have hJ:0≤J*η^2:=(norm_nonneg G).trans hGN
    have hScale:=mul_le_mul_of_nonneg_left hGN (by norm_num:0≤(19/16:ℝ))
    nlinarith only [hAreaN,hScale,hJ]
  refine ⟨hgReal,hgHigh,hgNorm,hBaseProfile,hSum,hNorm,hGain.1,hG2,hAreaSum,hAreaNorm,?_⟩
  have hFinal:=mul_le_mul_of_nonneg_left hCap (by norm_num:0≤(11/8:ℝ))
  nlinarith only [hAreaNorm,hFinal]

end EulerLean.Patch.WienerAdmissibleDeformation
