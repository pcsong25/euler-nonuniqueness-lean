import EulerLean.Patch.WienerAdmissibleDeformation
import EulerLean.Patch.WienerSquaredRadiusConstraints
import EulerLean.Patch.WienerAdmissibleSupport

/-!
# The SAME actual material graph has the full source constraints

Source PDF26--27 (3.14)--(3.16). Genuine available-strip profiles and
intrinsic mode identity identify ANY provided fixed-base state before
its reality, high modes, weighted sums and physical density are derived.
The fixed half-strip gap proves order2 summability and the quantitative
sum bound with a constant fixed before eta, time and the exterior history.

The SAME selected full area graph has zero mode zero, high part equal to
the given state, a positive principal-square-root radius and the actual
angular centroid constraint on [0,2*pi]. True essential support is strictly
inside the open ball of radius2eta. No regularity, ODE, higher norm,
graph constraint or support certificate is supplied for the state.
-/

noncomputable section
namespace EulerLean.Patch.WienerAdmissibleGraph
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerAreaChart WienerAreaChartGeometry FourierAngularDerivative
open scoped Topology
local notation "E"=>Space ℤ

def boundConstant (κ J:ℝ):ℝ:=max 1 ((2+2/κ)*J)

/-- Literal conclusions for one actual physical slice. This transparent
predicate is an output package; the theorem below derives every clause. -/
def Properties {ρ:ℝ} (hρ:0≤ρ) (η κ Λ J:ℝ) (μ:ℝ→Plane→ℝ) (t:ℝ) (g:E):Prop:=
  WienerReality.reality g=g ∧ WienerProjections.low g=0 ∧ ‖g‖≤J*η^2 ∧
    μ t=ᵐ[volume] WienerSlowPhysicalEvolution.initialDensity hρ η
      (MaterialDiskForcingTime.firstMoment μ t) g ∧
    Summable (fun m=>weight (κ-Λ*t) 1 m*‖coefficients (weight ρ 1) g m‖) ∧
    Summable (fun m=>weight (κ/2-Λ*t) 2 m*‖coefficients (weight ρ 1) g m‖) ∧
    wienerNorm (κ-Λ*t) 1 (coefficients (weight ρ 1) g)+
      wienerNorm (κ/2-Λ*t) 2 (coefficients (weight ρ 1) g)≤boundConstant κ J*η^2 ∧
    Summable (fun m=>weight (κ/2-Λ*t) 1 m*‖areaCoefficients hρ g m‖) ∧
    wienerNorm (κ/2-Λ*t) 1 (areaCoefficients hρ g)≤1/16 ∧
    areaCoefficients hρ g 0=0 ∧ WienerProjections.high (area hρ (coordinate hρ g))=g ∧
    (∀θ:ℝ,(WienerRadialChart.radius hρ (coordinate hρ g) θ)^2=
      1+2*(angular (areaCoefficients hρ g) θ).re ∧
      WienerRadialChart.radius hρ (coordinate hρ g) θ=
        Real.sqrt (1+2*(angular (areaCoefficients hρ g) θ).re)) ∧
    (∫θ in 0..2*Real.pi,(WienerRadialChart.radius hρ (coordinate hρ g) θ)^3 • kernelCircle 1 θ)=0 ∧
    SourceEssentialSupport.essentialSupport (μ t)⊆
      Metric.ball (MaterialDiskForcingTime.firstMoment μ t) (2*η)

theorem bounds {H η ε κ Λ J Q₀ L ρ:ℝ} (hρ:0≤ρ) (hη:0<η) (hκ:0<κ)
    (hCap:J*η^2≤1/1024) {V:ℝ→Plane→Plane} {μ:ℝ→Plane→ℝ}
    (hAd:∀t∈Icc (0:ℝ) H,WienerAdmissiblePrefix.AdmissibleAt η ε κ Λ (J*η^2) Q₀ L V μ t)
    (hRange:∀t∈Icc (0:ℝ) H,ρ≤κ/2-Λ*t)
    (g:Icc (0:ℝ) H→E)
    (hModes:∀t:Icc (0:ℝ) H,coefficients (weight ρ 1) (g t)=WienerIntrinsicProfile.modes η (μ t)):
    1≤boundConstant κ J ∧ ∀t:Icc (0:ℝ) H,Properties hρ η κ Λ J μ t (g t):=by
  refine ⟨le_max_left _ _,?_⟩
  intro t
  obtain ⟨hReal,hHigh,hNorm,hProfile,hBigSum,hBig,hSmallSum,hSmall,hAreaSum,_,hAreaSmall⟩:=
    WienerAdmissibleDeformation.bounds hρ hη hκ hCap hAd hRange g hModes t
  have hg:‖g t‖≤1/64:=hNorm.trans (hCap.trans (by norm_num))
  have hTotal:=add_le_add hBig hSmall
  have hAlgebra:J*η^2+(1+2/κ)*J*η^2=((2+2/κ)*J)*η^2:=by ring
  rw [hAlgebra] at hTotal
  have hBound:wienerNorm (κ-Λ*t) 1 (coefficients (weight ρ 1) (g t))+
      wienerNorm (κ/2-Λ*t) 2 (coefficients (weight ρ 1) (g t))≤boundConstant κ J*η^2:=
    hTotal.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg η))
  have hConstraints:=WienerSquaredRadiusConstraints.source_constraints hρ (g t) hg hHigh hReal
  have hSupport:=WienerAdmissibleSupport.support hη (hCap.trans (by norm_num)) (hAd t t.property)
  exact ⟨hReal,hHigh,hNorm,hProfile,hBigSum,hSmallSum,hBound,hAreaSum,hAreaSmall,
    hConstraints.1,hConstraints.2.1,fun θ=>
      ⟨WienerSquaredRadiusConstraints.radius_squared hρ (g t) hg hReal θ,hConstraints.2.2.1 θ⟩,
    hConstraints.2.2.2,hSupport.2.2.2⟩

end EulerLean.Patch.WienerAdmissibleGraph
