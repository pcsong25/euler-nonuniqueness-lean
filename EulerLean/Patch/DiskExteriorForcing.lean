/-
Actual disk exterior forcing and its Fourier bounds, source PDF85.
The scalar function is literally the real part of exp(-i theta) times
the physical eta V(b+eta e_theta) MINUS ITS ACTUAL disk mean, with the
phase multiplying BOTH terms. Genuine local antiholomorphic Taylor and
Cauchy estimates prove the coefficient array, its true high/real symmetry,
and actual weighted L1 summability before the O(eta^2 A) Wiener bound.
The normalization is the literal probability density1/pi on the unit disk.
No prescribed centroid dynamics, coefficient forcing oracle, derivative
in time, phase retuning or coupled Galerkin/contour solution is assumed.
-/
import EulerLean.Patch.DiskForcingCoefficients

noncomputable section
namespace EulerLean.Patch.DiskExteriorForcing
open Set MeasureTheory Metric FourierReconstruction RadialMonomialMean ExteriorTaylorCoefficients
open Euler.PlanarDivCurl Euler.PlanarConvection CircularMultiplier
private local instance twoPiPositive : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2*Real.pi)

def normal (η : ℝ) (V : Plane → Plane) (b : Plane) (θ : 𝕋) : ℝ :=
  (fourier (-1) θ*(η • V (b+η • fourier 1 θ)-
    ∫ y:Plane,DiskDensity.density 1 y • (η • V (b+η • y)))).re

theorem star_character_power (n : ℕ) (θ : 𝕋) :
    (star (fourier 1 θ))^n=fourier (-(n:ℤ)) θ := by
  have hp (k : ℕ) : fourier (k:ℤ) θ=(fourier 1 θ)^k := by
    induction k with
    | zero => simp only [Nat.cast_zero,fourier_zero,pow_zero]
    | succ k ih => rw [Nat.cast_succ,fourier_add,ih,pow_succ]
  rw [fourier_neg,hp]
  exact (star_pow _ _).symm

theorem boundary_series {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane}
    (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S, divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S, curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R η : ℝ} (hball : closedBall b R⊆S)
    (hη : 0<η) (hηR : η≤R/4) (θ : 𝕋) :
    HasSum (fun n => normalizedCoefficient η V b (n+1)*fourier (DiskForcingCoefficients.mode n) θ)
      (fourier (-1) θ*(η • V (b+η • fourier 1 θ)-η • V b)) := by
  have hy : ‖fourier 1 θ‖<2 := by simp only [fourier_apply,Circle.norm_coe]; norm_num
  have hh := (hasSum_nat_add_iff' 1).mpr
    (RadialExteriorMean.normalized_hasSum hS hV hdiv hcurl hball hη hηR hy)
  have hc0 : normalizedCoefficient η V b 0=η • V b := by
    simp only [normalizedCoefficient,Nat.zero_add,pow_one,coefficient_zero,Complex.real_smul]
  simp only [Finset.sum_range_one,pow_zero,mul_one,hc0] at hh
  have ht := hh.const_smul (fourier (-1) θ)
  convert! ht using 1
  funext n
  simp only [smul_eq_mul]
  rw [star_character_power]
  calc
    _ = normalizedCoefficient η V b (n+1)*(fourier (-1) θ*fourier (-(↑(n+1):ℤ)) θ) := by
      rw [← fourier_add,show (-1:ℤ)+-(↑(n+1):ℤ)=DiskForcingCoefficients.mode n by
        dsimp [DiskForcingCoefficients.mode]
        omega]
    _ = _ := by ring

theorem actual_coefficients {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane}
    (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S, divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S, curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : closedBall b R⊆S)
    (hA : ∀ x∈sphere b R, ‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    Summable (fun m => ‖DiskForcingCoefficients.coefficients (normalizedCoefficient η V b) m‖) ∧
      (∀ θ:𝕋,reconstruct (DiskForcingCoefficients.coefficients (normalizedCoefficient η V b)) θ=
        (normal η V b θ:ℂ)) ∧
      (∀ m:ℤ,fourierCoeff (fun θ:𝕋 => (normal η V b θ:ℂ)) m=
        DiskForcingCoefficients.coefficients (normalizedCoefficient η V b) m) := by
  have hcs := (normalized_coefficient_sum hS hV hdiv hcurl hR hball hA hη hηR).1
  have hc : Summable (fun n => ‖normalizedCoefficient η V b (n+1)‖) :=
    hcs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n =>
      le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ)≤2)))
  have hn := DiskForcingCoefficients.complex_summable hc
  have hw := (DiskForcingCoefficients.weighted_bound (ρ := 0) (by norm_num) hcs).1
  have ho := (CircularLogSeriesVelocity.summability_of_weighted (by norm_num : (0:ℝ)≤0) hw).1
  have he (θ : 𝕋) : reconstruct (DiskForcingCoefficients.complexCoefficients
      (normalizedCoefficient η V b)) θ=fourier (-1) θ*(η • V (b+η • fourier 1 θ)-η • V b) :=
    (DiskForcingCoefficients.complex_hasSum hc θ).unique (boundary_series hS hV hdiv hcurl hball hη hηR θ)
  have hvalue (θ : 𝕋) : reconstruct (DiskForcingCoefficients.coefficients (normalizedCoefficient η V b)) θ=
      (normal η V b θ:ℂ) := by
    rw [DiskForcingCoefficients.coefficients,WienerRadialProjection.reconstruct_realPart hn θ,he θ]
    simp only [normal,(DiskExteriorMean.exterior_mean hS hV hdiv hcurl hR hball hA hη hηR).2]
  refine ⟨ho,hvalue,?_⟩
  intro m
  have heq : (fun θ:𝕋 => (normal η V b θ:ℂ))=
      reconstruct (DiskForcingCoefficients.coefficients (normalizedCoefficient η V b)) := funext (fun θ => (hvalue θ).symm)
  rw [heq,fourierCoeff_reconstruct ho]

theorem weighted_bound {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane}
    (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S, divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S, curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η ρ : ℝ} (hR : 0<R) (hball : closedBall b R⊆S)
    (hA : ∀ x∈sphere b R, ‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) (hρ : ρ≤1/4) :
    Summable (fun m => weight ρ 1 m*‖DiskForcingCoefficients.coefficients (normalizedCoefficient η V b) m‖) ∧
      wienerNorm ρ 1 (DiskForcingCoefficients.coefficients (normalizedCoefficient η V b))≤
        (4*DiskForcingCoefficients.boundConstant)*A*η^2 := by
  have hc := normalized_coefficient_sum hS hV hdiv hcurl hR hball hA hη hηR
  have hb := DiskForcingCoefficients.weighted_bound hρ hc.1
  exact ⟨hb.1,hb.2.trans ((mul_le_mul_of_nonneg_left hc.2 DiskForcingCoefficients.boundConstant_pos.le).trans_eq (by ring))⟩

theorem forcing_properties {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane}
    (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S, divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S, curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η ρ : ℝ} (hR : 0<R) (hball : closedBall b R⊆S)
    (hA : ∀ x∈sphere b R, ‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) (hρ : ρ≤1/4) :
    let f : ℤ → ℂ := fourierCoeff (fun θ:𝕋 => (normal η V b θ:ℂ))
    Summable (fun m => weight ρ 1 m*‖f m‖) ∧
      wienerNorm ρ 1 f≤(4*DiskForcingCoefficients.boundConstant)*A*η^2 ∧
      (∀ m:ℤ, |(m:ℝ)|<2 → f m=0) ∧ (∀ m:ℤ, f (-m)=star (f m)) := by
  dsimp only
  have hc := actual_coefficients hS hV hdiv hcurl hR hball hA hη hηR
  have he : fourierCoeff (fun θ:𝕋 => (normal η V b θ:ℂ))=
      DiskForcingCoefficients.coefficients (normalizedCoefficient η V b) := funext hc.2.2
  rw [he]
  have hb := weighted_bound hS hV hdiv hcurl hR hball hA hη hηR hρ
  exact ⟨hb.1,hb.2,DiskForcingCoefficients.low_zero _,DiskForcingCoefficients.reality _⟩

end EulerLean.Patch.DiskExteriorForcing
