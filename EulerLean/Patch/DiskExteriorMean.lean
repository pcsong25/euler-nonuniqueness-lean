/-
Actual unit-disk exterior mean, source PDF85.
The genuine probability-Haar coefficient of the constant angular power
proves C0=1 and Cn=0 for n>0. The radial density at the zero graph is
literally the normalized open unit-disk density. Its tested monomial
integrals and the actual locally antiholomorphic exterior Taylor theorem
therefore give mean(eta V(b+eta y))=eta V(b), with genuine L1 first.
No mean-value property, harmonic averaging, centroid orbit or forcing
array is assumed. The boundary-normal Fourier identification is separate.
-/
import EulerLean.Patch.RadialExteriorMean
import EulerLean.Patch.WienerRadialProjection

noncomputable section
namespace EulerLean.Patch.DiskExteriorMean
open Set MeasureTheory Metric RadialMonomialMean FourierRadialConstraints
open ExteriorTaylorCoefficients Euler.PlanarDivCurl Euler.PlanarConvection
private local instance twoPiPositive : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2*Real.pi)

theorem angularPower_zero (n : ℕ) : angularPower (0:ℤ → ℂ) n=(fourier 0:C(𝕋,ℂ)) := by
  ext θ
  simp [angularPower,FourierReconstruction.reconstruct]

theorem momentCoefficient_zero (n : ℕ) :
    momentCoefficient (0:ℤ → ℂ) n=if n=0 then 1 else 0 := by
  classical
  rw [momentCoefficient,angularPower_zero,fourierCoeff_fourier]
  by_cases hn : n=0
  · subst n
    norm_num
  · have hne : (n:ℤ)≠0 := by exact_mod_cast hn
    simp only [if_neg hn,Pi.single_eq_of_ne hne,smul_zero]

theorem profile_zero : profile (0:ℤ → ℂ)=fun _ => 1 := by
  funext θ
  simp [profile,FourierAngularDerivative.angular,FourierReconstruction.reconstruct]

theorem density_zero : RadialAreaCentroid.density (profile (0:ℤ → ℂ))=DiskDensity.density 1 := by
  rw [profile_zero]
  have hs : RadialDomain.domain (fun _ => 1)=ball (0:Plane) 1 := by
    ext y
    simp only [RadialDomain.domain,mem_ofPred_eq,mem_ball_zero_iff]
  simp only [RadialAreaCentroid.density,DiskDensity.density,hs,one_pow,mul_one]

theorem monomial_mean (n : ℕ) :
    Integrable (fun y:Plane => DiskDensity.density 1 y • (star y)^n) volume ∧
      (∫ y:Plane,DiskDensity.density 1 y • (star y)^n)=if n=0 then 1 else 0 := by
  have hh := profile_monomial_integral (f := (0:ℤ → ℂ))
    (by simp) (by simp) (by simp) n
  simpa only [density_zero,momentCoefficient_zero] using hh

theorem exterior_mean {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane}
    (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S, divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S, curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : closedBall b R⊆S)
    (hA : ∀ x∈sphere b R, ‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    Integrable (fun y:Plane => DiskDensity.density 1 y • (η • V (b+η • y))) volume ∧
      (∫ y:Plane,DiskDensity.density 1 y • (η • V (b+η • y)))=η • V b := by
  have hh := RadialExteriorMean.profile_exterior_integral (f := (0:ℤ → ℂ))
    (by simp) (by simp) (by simp) hS hV hdiv hcurl hR hball hA hη hηR
  rw [density_zero] at hh
  refine ⟨hh.1,?_⟩
  have he (n : ℕ) : normalizedCoefficient η V b n*momentCoefficient (0:ℤ → ℂ) n=
      if n=0 then normalizedCoefficient η V b 0 else 0 := by
    rw [momentCoefficient_zero]
    by_cases hn : n=0 <;> simp [hn]
  have hs : HasSum (fun n:ℕ => normalizedCoefficient η V b n*momentCoefficient (0:ℤ → ℂ) n)
      (normalizedCoefficient η V b 0) := by
    simp_rw [he]
    exact hasSum_ite_eq 0 _
  rw [hh.2.2.unique hs]
  simp only [normalizedCoefficient,Nat.zero_add,pow_one,coefficient_zero,Complex.real_smul]

end EulerLean.Patch.DiskExteriorMean
