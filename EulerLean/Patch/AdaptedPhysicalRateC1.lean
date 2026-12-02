import EulerLean.Patch.AdaptedRateChainC1
import EulerLean.Patch.AdaptedPhysicalRate

/-!
# Actual self, temporal and remainder material identity from first-order data

Source PDF pp.78--79. Actual differentiability of the ORIGINAL full scalar
and the TRUE literal totalCorrection derivative feed the proved C1
material chain. Genuine spatial smoothness alone supplies the exact
frozen Hamiltonian tangency, including the origin. Actual canonical
rotation of the SAME density and the original centered velocity identity
then give self + temporal + regular remainder with the original sign.

No time derivative of the prescribed stream or joint temporal C3 is
assumed. The supplied genuine correction jet is discharged by the source
matching time-cost producer; its value may be the radial-only rate. No
weighted-integrability, moment equation, rate estimate, transport PDE or
assigned material identity is an input. Source applications derive the
scalar differentiability from the actual matching-field C1 theorem.
-/

noncomputable section
namespace EulerLean.Patch.AdaptedPhysicalRateC1
open Set Filter MeasureTheory Euler TransportMoment AdaptedRadius AdaptedParameterScalar
open AdaptedRateDecomposition PointwiseClusterReplacement IntervalClusterRemainder
open scoped ENNReal Topology

theorem material_rate_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (i : ι)
    {Ψ : ℝ×Plane → ℝ} {θ Ω : ℝ → ℝ} {t q : ℝ} {y : Plane}
    (hbJet : ∀j,HasDerivAt (centroid (μ j)) (deriv (centroid (μ j)) t) t)
    (hθ : HasDerivAt θ (Ω t) t) (hΩ : HasDerivAt Ω (deriv Ω t) t)
    (hε : ε i≠0) (h1 : MemLp (μ i t) 1 volume) (hTop : MemLp (μ i t) ⊤ volume)
    (hb : ∀j,j≠i→centroid (μ i) t≠centroid (μ j) t)
    (hx : ∀j,j≠i→CenteredRotatingDensity.coordinates (centroid (μ i) t) (θ t) y≠centroid (μ j) t)
    (hΨb : DifferentiableAt ℝ (fun x=>Ψ (t,x)) (centroid (μ i) t))
    (hΨx : ContDiffAt ℝ (⊤:ℕ∞) (fun x=>Ψ (t,x))
      (CenteredRotatingDensity.coordinates (centroid (μ i) t) (θ t) y))
    (hScalar : DifferentiableAt ℝ (scalar ε i Ψ)
      (parameterPath (fun j=>centroid (μ j)) θ Ω t,
        CenteredRotatingDensity.coordinates (centroid (μ i) t) (θ t) y))
    (hTime : HasDerivAt (fun s=>AdaptedTotalTimeBounds.totalCorrection ε
      (fun j=>centroid (μ j)) θ Ω Ψ i s y) q t)
    (hstreamb : perp (gradient (fun x=>Ψ (t,x)) (centroid (μ i) t))=
      exteriorVelocity ε μ u t (centroid (μ i) t))
    (hstreamx : perp (gradient (fun x=>Ψ (t,x))
      (CenteredRotatingDensity.coordinates (centroid (μ i) t) (θ t) y))=
      exteriorVelocity ε μ u t (CenteredRotatingDensity.coordinates (centroid (μ i) t) (θ t) y)) :
    let b:=fun j=>centroid (μ j)
    let a:=parameterPath b θ Ω
    let F:=fun z=>parameterPower ε i Ψ (a t,z)
    fderiv ℝ (scalar ε i Ψ)
      (a t,CenteredRotatingDensity.coordinates (b i t) (θ t) y)
      (deriv a t,u t (CenteredRotatingDensity.coordinates (b i t) (θ t) y))=
      fderiv ℝ F y (ε i • (canonicalVelocity
        (CenteredRotatingDensity.density (μ i t) (b i t) (θ t)) y-kernel y))+
      24*F y*q+fderiv ℝ F y (rotatedRemainder ε μ u i t (θ t) y) := by
  let b:=fun j=>centroid (μ j)
  let a:=parameterPath b θ Ω
  let F:=fun z=>parameterPower ε i Ψ (a t,z)
  have ha : HasDerivAt a (1,fun j=>deriv (centroid (μ j)) t,Ω t,deriv Ω t) t :=
    hasDerivAt_parameterPath hbJet hθ hΩ
  change HasDerivAt (fun s=>parameterCorrection ε i Ψ (a s,y)) q t at hTime
  have hchain := AdaptedRateChainC1.material_chain_source_angle ε i (a:=a) ha rfl hScalar hTime
    (u t (CenteredRotatingDensity.coordinates (b i t) (θ t) y))
  change fderiv ℝ (scalar ε i Ψ)
    (a t,CenteredRotatingDensity.coordinates (b i t) (θ t) y)
    ((1,fun j=>deriv (centroid (μ j)) t,Ω t,deriv Ω t),
      u t (CenteredRotatingDensity.coordinates (b i t) (θ t) y))=_ at hchain
  have hsplit := AdaptedPhysicalRate.rotated_velocity_decomposition ε μ u i t (θ t) (Ω t)
    h1 hTop hb hx hΨb (hΨx.differentiableAt (by simp)) hstreamb hstreamx
  have hreg : DifferentiableAt ℝ (regularStream ε i Ψ (a t))
      (CenteredRotatingDensity.coordinates (b i t) (θ t) y) :=
    (contDiffAt_regularPointStream ε (fun j=>b j t) i hx hΨx).differentiableAt (by simp)
  have htangent : fderiv ℝ F y
      (frozenField (regularPointStream ε (fun j=>b j t) i (fun x=>Ψ (t,x)))
        (b i t) (θ t) (ε i) (Ω t) y)=0 := adaptedPower_tangent hε hreg 12
  change fderiv ℝ (scalar ε i Ψ)
    (a t,CenteredRotatingDensity.coordinates (b i t) (θ t) y)
    (deriv a t,u t (CenteredRotatingDensity.coordinates (b i t) (θ t) y))=_
  rw [ha.deriv,hchain]
  change 24*F y*q+fderiv ℝ F y ((rotation (Circle.exp (θ t))).symm
    (u t (CenteredRotatingDensity.coordinates (centroid (μ i) t) (θ t) y)-
      deriv (centroid (μ i)) t)-Ω t • perp y)=_
  rw [hsplit,map_add,map_add,htangent,zero_add]
  ring

end EulerLean.Patch.AdaptedPhysicalRateC1
