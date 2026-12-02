/-
GLOBAL all-order physical self-field comparison of the SAME actual material
profiles, source PDF27 (3.18), PDF88. Physical probability tags are literally
the inverse spatial rescalings d^-2 mu(x/d), with no circulation divisor.
True dilation quasi-preservation and scalar algebra transfer the ACTUAL AE
profiles to radius a=d*eta and centers d times the original raw centroids.
Global admissibility and intrinsic modes derive all small-chart guards and
the actual smaller-strip DIFFERENCE sum before any kernel or Cauchy bound.
The final original singular rows are genuinely integrable before their
recentered velocity is C-infinity and its EVERY real Frechet derivative
is bounded by C_n |Gamma| a² distance^(-n-3) times the literal graph difference.
No physical profile, derivative estimate, local-growth law, moment, velocity
identity, PDE or proportional-difference bound is assumed.
-/
import EulerLean.Patch.WienerAdmissibleDeformation
import EulerLean.Patch.SameCenteredAllDerivativeComparison

noncomputable section
namespace EulerLean.Patch.WienerAdmissibleSelfField
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerAreaChart WienerAreaChartGeometry
open scoped Topology
local notation "E"=>Space ℤ

def physicalDensity (d:ℝ) (μ:Plane→ℝ):Plane→ℝ:=CanonicalSpatialRescaling.density d⁻¹ 1 μ

theorem physical_profile {d η:ℝ} (hd:0<d) (hη:0<η) (b:Plane) (R:ℝ→ℝ):
    physicalDensity d (TranslatedRadialDensityPath.density η b R)=
      TranslatedRadialDensityPath.density (d*η) (d • b) R:=by
  funext x
  have hArg:η⁻¹ • (d⁻¹ • x-b)=(d*η)⁻¹ • (x-d • b):=by
    rw [smul_sub,smul_sub,smul_smul,smul_smul,mul_inv_rev]
    congr 1
    congr 1
    field_simp [hd.ne',hη.ne']
  simp only [physicalDensity,CanonicalSpatialRescaling.density,div_one,
    TranslatedRadialDensityPath.density_eq,hArg]
  rw [mul_inv_rev,mul_pow]
  ring

theorem bounds {H η ε κ Λ J Q₀ L ρ:ℝ} (hρ:0≤ρ) (hη:0<η) (hκ:0<κ)
    (hCap:J*η^2≤1/1024) {V:Fin 2→ℝ→Plane→Plane} {μ:Fin 2→ℝ→Plane→ℝ}
    (hAd:∀i,∀t∈Icc (0:ℝ) H,WienerAdmissiblePrefix.AdmissibleAt η ε κ Λ (J*η^2) Q₀ L (V i) (μ i) t)
    (hRange:∀t∈Icc (0:ℝ) H,ρ≤κ/2-Λ*t)
    (g:Fin 2→Icc (0:ℝ) H→E)
    (hModes:∀i,∀t:Icc (0:ℝ) H,coefficients (weight ρ 1) (g i t)=WienerIntrinsicProfile.modes η (μ i t))
    (t:Icc (0:ℝ) H) {d:ℝ} (hd:0<d) (Γ:ℝ) (b x:Plane) (hfar:4*(d*η)≤‖x-b‖):
    let ν:=fun i:Fin 2=>physicalDensity d (μ i t)
    let B:=fun i:Fin 2=>d • MaterialDiskForcingTime.firstMoment (μ i) t
    let u:Plane→Plane:=fun z=>canonicalVelocity (fun y=>Γ*ν 0 y) (z+B 0-b)-
      canonicalVelocity (fun y=>Γ*ν 1 y) (z+B 1-b)
    let D:=wienerNorm (κ/2-Λ*t) 1 (coefficients (weight ρ 1) (g 0 t-g 1 t))
    (∀i,Integrable (fun y:Plane=>ν i y • y) volume ∧ (∫y:Plane,ν i y • y)=B i) ∧
      Integrable (fun y:Plane=>(Γ*ν 0 y) • kernel (x+B 0-b-y)) volume ∧
      Integrable (fun y:Plane=>(Γ*ν 1 y) • kernel (x+B 1-b-y)) volume ∧
      ContDiffAt ℝ (⊤:ℕ∞) u x ∧
      ∀n:ℕ,‖iteratedFDeriv ℝ n u x‖≤SameCenteredAllDerivativeBounds.derivativeConstant n*
        |Γ| *(d*η)^2/‖x-b‖^(n+3)*D:=by
  have hDef (i:Fin 2):=WienerAdmissibleDeformation.bounds hρ hη hκ hCap (hAd i) hRange (g i) (hModes i) t
  have hSmall:J*η^2≤1/64:=hCap.trans (by norm_num)
  have hNorm (i:Fin 2):‖g i t‖≤1/64:=(hDef i).2.2.1.trans hSmall
  have hTag (i:Fin 2):μ i t=ᵐ[volume] WienerSlowPhysicalEvolution.initialDensity hρ η
      (MaterialDiskForcingTime.firstMoment (μ i) t) (g i t):=(hDef i).2.2.2.1
  have hPhysical (i:Fin 2):physicalDensity d (μ i t)=ᵐ[volume]
      TranslatedRadialDensityPath.density (d*η) (d • MaterialDiskForcingTime.firstMoment (μ i) t)
        (WienerRadialChart.radius hρ (coordinate hρ (g i t))):=by
    have hAE:physicalDensity d (μ i t)=ᵐ[volume]
        physicalDensity d (WienerSlowPhysicalEvolution.initialDensity hρ η
          (MaterialDiskForcingTime.firstMoment (μ i) t) (g i t)):=by
      filter_upwards [(Measure.quasiMeasurePreserving_smul (volume:Measure Plane) (inv_ne_zero hd.ne')).ae (hTag i)] with y hy
      change (d⁻¹^2/1)*μ i t (d⁻¹ • y)=
        (d⁻¹^2/1)*WienerSlowPhysicalEvolution.initialDensity hρ η
          (MaterialDiskForcingTime.firstMoment (μ i) t) (g i t) (d⁻¹ • y)
      rw [hy]
    change physicalDensity d (μ i t)=ᵐ[volume] physicalDensity d
      (TranslatedRadialDensityPath.density η (MaterialDiskForcingTime.firstMoment (μ i) t)
        (WienerRadialChart.radius hρ (coordinate hρ (g i t)))) at hAE
    rw [physical_profile hd hη] at hAE
    exact hAE
  have hMoments (i:Fin 2):Integrable (fun y:Plane=>physicalDensity d (μ i t) y • y) volume ∧
      (∫y:Plane,physicalDensity d (μ i t) y • y)=d • MaterialDiskForcingTime.firstMoment (μ i) t:=by
    have hh:=WienerPhysicalCentroid.centroid hρ (mul_pos hd hη) (g i t) (hNorm i)
      (hDef i).2.1 (hDef i).1 (d • MaterialDiskForcingTime.firstMoment (μ i) t)
    have hAE: (fun y:Plane=>physicalDensity d (μ i t) y • y)=ᵐ[volume]
        (fun y:Plane=>TranslatedRadialDensityPath.density (d*η)
          (d • MaterialDiskForcingTime.firstMoment (μ i) t)
          (WienerRadialChart.radius hρ (coordinate hρ (g i t))) y • y):=
      (hPhysical i).mono (fun y hy=>congrArg (fun r:ℝ=>r • y) hy)
    exact ⟨hh.1.congr hAE.symm,(integral_congr_ae hAE).trans hh.2⟩
  have hSum (i:Fin 2):Summable (fun m=>weight (κ/2-Λ*t) 1 m*‖coefficients (weight ρ 1) (g i t) m‖):=
    (WienerNormalRemainder.summable_lower (k:=1) (hDef i).2.2.2.2.2.2.1).1
  have hDiff:Summable (fun m=>weight (κ/2-Λ*t) 1 m*‖coefficients (weight ρ 1) (g 0 t-g 1 t) m‖):=by
    rw [WienerLogDifference.coefficients_sub]
    exact (RadialExteriorMonomialBounds.sub_bound (hSum 0) (hSum 1)).1
  have hResult (n:ℕ):=SameCenteredAllDerivativeComparison.bounds_of_ae_charts
    hρ (hρ.trans (hRange t t.property)) (mul_pos hd hη) Γ
    (d • MaterialDiskForcingTime.firstMoment (μ 0) t) (d • MaterialDiskForcingTime.firstMoment (μ 1) t)
    b x hfar (g 0 t) (g 1 t) (hNorm 0) (hNorm 1)
    (hDef 0).2.1 (hDef 0).1 (hDef 1).2.1 (hDef 1).1 hDiff (hPhysical 0) (hPhysical 1) n
  exact ⟨hMoments,(hResult 0).1,(hResult 0).2.1,(hResult 0).2.2.1,fun n=>(hResult n).2.2.2⟩

end EulerLean.Patch.WienerAdmissibleSelfField
