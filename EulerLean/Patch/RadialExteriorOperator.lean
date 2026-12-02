/-
Actual fixed-graph exterior area operator for source (7.12)-(7.13), PDF82/85.
The mean is the literal pi^-1-weighted DOMAIN integral, normalized only
after the SAME unit-mass chart is proved. Radius and slope come from the
SAME genuinely reconstructed Fourier series. The division-free
area operator is R*Re W-R_theta*Im W, where exp(-i theta) multiplies BOTH
the exterior field and its mean. Actual local continuity proves Haar L1
before taking Fourier coefficients. The physical normal formula is proved.
Actual bounded radial densities also discharge singular self-centroid
cancellation before averaging the full canonical-plus-exterior velocity.
No centroid orbit, mean certificate, local-Lipschitz field, time derivative,
Galerkin trajectory or contour evolution is supplied as an assumption.
-/
import EulerLean.Patch.RadialExteriorMean
import EulerLean.Patch.RadialSelfNormalExpansion
import EulerLean.Patch.KernelMoment

noncomputable section
namespace EulerLean.Patch.RadialExteriorOperator
open Set MeasureTheory Metric Euler FourierReconstruction FourierAngularDerivative FourierRadialConstraints
open RadialMonomialMean RadialSeriesMean
open scoped ENNReal
private local instance twoPiPositive : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2*Real.pi)
local notation "Haar" => (AddCircle.haarAddCircle:Measure 𝕋)

def radius (f : ℤ → ℂ) : C(𝕋,ℝ) :=
  ⟨fun θ => 1+(reconstruct f θ).re,continuous_const.add (Complex.continuous_re.comp (reconstruct f).continuous)⟩
def slope (f : ℤ → ℂ) : C(𝕋,ℝ) :=
  ⟨fun θ => (reconstruct (derivativeCoefficients f) θ).re,
    Complex.continuous_re.comp (reconstruct _).continuous⟩
def mean (η : ℝ) (V : Plane → Plane) (b : Plane) (f : ℤ → ℂ) : Plane :=
  ∫ y:Plane,RadialAreaCentroid.density (profile f) y • (η • V (b+η • y))
def boundary (η : ℝ) (b : Plane) (f : ℤ → ℂ) (θ : 𝕋) : Plane :=
  b+η • (radius f θ • fourier 1 θ)
def deRotated (η : ℝ) (V : Plane → Plane) (b : Plane) (f : ℤ → ℂ) (θ : 𝕋) : Plane :=
  fourier (-1) θ*(η • V (boundary η b f θ)-mean η V b f)
def areaNormal (η : ℝ) (V : Plane → Plane) (b : Plane) (f : ℤ → ℂ) (θ : 𝕋) : ℝ :=
  radius f θ*(deRotated η V b f θ).re-slope f θ*(deRotated η V b f θ).im

theorem radius_coe (f : ℤ → ℂ) (θ : ℝ) : radius f (θ:𝕋)=profile f θ := rfl

theorem slope_coe {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hd : Summable (fun m:ℤ => |(m:ℝ)| *‖f m‖)) (θ : ℝ) :
    slope f (θ:𝕋)=deriv (profile f) θ := by
  rw [RadialSelfNormalExpansion.derivative_profile hf hd θ,(hasDerivAt_angular hf hd θ).deriv]
  rfl

theorem radius_bounds {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hs : (∑' m,‖f m‖)<1) (θ : 𝕋) : 0<radius f θ ∧ radius f θ<2 := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact ⟨profile_positive hf hs t,profile_lt_two hf hs t⟩

theorem continuous_boundary (η : ℝ) (b : Plane) (f : ℤ → ℂ) : Continuous (boundary η b f) :=
  continuous_const.add (((radius f).continuous.smul (fourier 1).continuous).const_smul η)

theorem boundary_mem {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hs : (∑' m,‖f m‖)<1) {S : Set Plane} {b : Plane} {R η : ℝ}
    (hball : closedBall b R⊆S) (hη : 0<η) (hηR : η≤R/4) (θ : 𝕋) : boundary η b f θ∈S := by
  apply hball
  rw [mem_closedBall,dist_eq_norm,boundary,add_sub_cancel_left,norm_smul,norm_smul,
    Real.norm_of_nonneg hη.le,Real.norm_of_nonneg (radius_bounds hf hs θ).1.le]
  simp only [fourier_apply,Circle.norm_coe,mul_one]
  have hh := (radius_bounds hf hs θ).2
  nlinarith only [hh,hη,hηR]

theorem continuous_areaNormal {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hs : (∑' m,‖f m‖)<1) {S : Set Plane} {V : Plane → Plane} (hV : ContinuousOn V S)
    {b : Plane} {R η : ℝ} (hball : closedBall b R⊆S) (hη : 0<η) (hηR : η≤R/4) :
    Continuous (areaNormal η V b f) := by
  have hc := hV.comp_continuous (continuous_boundary η b f) (boundary_mem hf hs hball hη hηR)
  have hw : Continuous (deRotated η V b f) :=
    (fourier (-1)).continuous.mul ((hc.const_smul η).sub continuous_const)
  exact ((radius f).continuous.mul (Complex.continuous_re.comp hw)).sub
    ((slope f).continuous.mul (Complex.continuous_im.comp hw))

theorem integrable_areaNormal {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hs : (∑' m,‖f m‖)<1) {S : Set Plane} {V : Plane → Plane} (hV : ContinuousOn V S)
    {b : Plane} {R η : ℝ} (hball : closedBall b R⊆S) (hη : 0<η) (hηR : η≤R/4) :
    Integrable (fun θ:𝕋 => (areaNormal η V b f θ:ℂ)) Haar :=
  (Complex.continuous_ofReal.comp (continuous_areaNormal hf hs hV hball hη hηR)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem physical_areaNormal {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hd : Summable (fun m:ℤ => |(m:ℝ)| *‖f m‖)) (hs : (∑' m,‖f m‖)<1)
    (η : ℝ) (V : Plane → Plane) (b : Plane) (θ : ℝ) :
    areaNormal η V b f (θ:𝕋)=profile f θ*inner ℝ
      (RadialNormalProjection.normal (profile f θ) (deriv (profile f) θ) (kernelCircle 1 θ))
      (η • V (b+η • RadialDomain.contour (profile f) θ)-mean η V b f) := by
  have he (m : ℤ) : fourier m (θ:𝕋)=LogKernelConvolution.boundaryMode m θ := by
    simp only [LogKernelConvolution.boundaryMode,CircularLogFourier.fourier_coe_source]
  have he1 : fourier 1 (θ:𝕋)=kernelCircle 1 θ := by
    rw [he,← RadialSelfVelocityExpansion.kernelCircle_eq_mode]
  rw [RadialSelfNormalExpansion.normal_coordinates]
  simp only [areaNormal,deRotated,boundary,radius_coe,slope_coe hf hd θ,he1,
    RadialDomain.contour,he (-1)]
  have hpos := (profile_positive hf hs θ).ne'
  field_simp [hpos]

theorem memLp_density {R : ℝ → ℝ} (hR : Continuous R) (p : ℝ≥0∞) :
    MemLp (RadialAreaCentroid.density R) p volume := by
  obtain ⟨M,hM⟩ := RadialDomain.domain_subset_closedBall hR
  exact memLp_indicator_const p (RadialDomain.measurableSet_domain hR) _
    (Or.inr ((measure_mono hM).trans_lt measure_closedBall_lt_top).ne)

theorem full_velocity_mean {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hreal : ∀ m,f (-m)=star (f m)) (hs : (∑' m,‖f m‖)<1)
    {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S, PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S, PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : closedBall b R⊆S)
    (hA : ∀ x∈sphere b R, ‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) (ε : ℝ) :
    let μ := RadialAreaCentroid.density (profile f)
    Integrable (fun y:Plane => μ y • (canonicalVelocity (fun z => ε*μ z) y+η • V (b+η • y))) volume ∧
      (∫ y:Plane,μ y • (canonicalVelocity (fun z => ε*μ z) y+η • V (b+η • y)))=mean η V b f := by
  dsimp only
  let μ := RadialAreaCentroid.density (profile f)
  change Integrable (fun y:Plane => μ y • (canonicalVelocity (fun z => ε*μ z) y+η • V (b+η • y))) volume ∧
    (∫ y:Plane,μ y • (canonicalVelocity (fun z => ε*μ z) y+η • V (b+η • y)))=mean η V b f
  have hμ1 := memLp_density (continuous_profile f) 1
  have hμtop := memLp_density (continuous_profile f) ⊤
  have hk := KernelMoment.canonical_self_centroid_cancellation hμ1 hμtop
  have hv := (RadialExteriorMean.profile_exterior_integral hf hreal hs hS hV hdiv hcurl hR hball hA hη hηR).1
  have he (y : Plane) : μ y • (canonicalVelocity (fun z => ε*μ z) y+η • V (b+η • y))=
      ε • (μ y • canonicalVelocity μ y)+μ y • (η • V (b+η • y)) := by
    simp only [canonicalVelocity,mul_smul,integral_smul,smul_add]
    rw [smul_comm (μ y) ε]
  dsimp only [μ] at he ⊢
  simp_rw [he]
  refine ⟨(hk.1.smul ε).add hv,?_⟩
  have hadd := integral_add (hk.1.smul ε) hv
  simp only [Pi.smul_apply] at hadd
  rw [hadd,integral_smul,hk.2,smul_zero,zero_add]
  rfl

end EulerLean.Patch.RadialExteriorOperator
