/-
Actual closed-contour mass and first-moment flux for a genuine C1 stream.
The outward conormal is -J gamma'. Its pairing with J grad P is exactly
-(P o gamma)'. Closed FTC and genuine vector integration by parts give
zero total flux and first-moment flux equal to the existing Green-domain
integral. Every scalar/vector boundary integral is proved integrable first.
In particular this applies to a bounded compact patch's actual C1 log
potential; no C1 assumption on the canonical velocity across its boundary
is needed. Patch/stream construction and normal-equation identification
are separate applications, not supplied tangency conclusions.
-/
import EulerLean.Patch.WienerAreaTangentUniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
namespace EulerLean.Patch.RadialStreamFlux
open Set Filter Metric MeasureTheory
open scoped Topology

def flux (P : Plane → ℝ) (γ : ℝ → Plane) (θ : ℝ) : ℝ :=
  inner ℝ (perp (gradient P (γ θ))) (-perp (deriv γ θ))

theorem hasDerivAt_stream_comp {P : Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {γ : ℝ → Plane} (hγ : ContDiff ℝ 1 γ) (θ : ℝ) :
    HasDerivAt (fun s => P (γ s)) (-flux P γ θ) θ := by
  have hh := ((hP.differentiable (by norm_num) (γ θ)).hasFDerivAt).comp_hasDerivAt θ
    ((hγ.differentiable (by norm_num) θ).hasDerivAt)
  have he : -flux P γ θ=fderiv ℝ P (γ θ) (deriv γ θ) := by
    have hrot (a b : Plane) : inner ℝ (perp a) (-perp b)= -inner ℝ a b := by
      simp [Complex.inner,perp_re,perp_im]
      ring
    rw [flux,hrot,neg_neg,inner_gradient_left]
  exact hh.congr_deriv he.symm

theorem continuous_flux {P : Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {γ : ℝ → Plane} (hγ : ContDiff ℝ 1 γ) : Continuous (flux P γ) := by
  have hd := (hP.comp hγ).continuous_deriv (by norm_num)
  apply hd.neg.congr
  intro θ
  have he : deriv (P ∘ γ) θ= -flux P γ θ := (hasDerivAt_stream_comp hP hγ θ).deriv
  change -deriv (P ∘ γ) θ=flux P γ θ
  rw [he,neg_neg]

theorem closed_flux {P : Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {γ : ℝ → Plane} (hγ : ContDiff ℝ 1 γ) (a b : ℝ) (hc : γ b=γ a) :
    IntervalIntegrable (flux P γ) volume a b ∧ (∫ θ in a..b,flux P γ θ)=0 := by
  have hi : IntervalIntegrable (flux P γ) volume a b := (continuous_flux hP hγ).intervalIntegrable a b
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hasDerivAt_stream_comp hP hγ θ) hi.neg
  rw [intervalIntegral.integral_neg,hc,sub_self] at hh
  exact ⟨hi,neg_eq_zero.mp hh⟩

theorem closed_first_flux {P : Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {γ : ℝ → Plane} (hγ : ContDiff ℝ 1 γ) (a b : ℝ) (hc : γ b=γ a) :
    IntervalIntegrable (fun θ => flux P γ θ • γ θ) volume a b ∧
      (∫ θ in a..b,flux P γ θ • γ θ)=∫ θ in a..b,P (γ θ) • deriv γ θ := by
  have hF := continuous_flux hP hγ
  have hI : IntervalIntegrable (fun θ => flux P γ θ • γ θ) volume a b :=
    (hF.smul hγ.continuous).intervalIntegrable a b
  have hIBP := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (hP.comp hγ).continuous.continuousOn hγ.continuous.continuousOn
    (fun θ _ => hasDerivAt_stream_comp hP hγ θ)
    (fun θ _ => (hγ.differentiable (by norm_num) θ).hasDerivAt)
    (hF.neg.intervalIntegrable a b) ((hγ.continuous_deriv (by norm_num)).intervalIntegrable a b)
  simp only [Function.comp_def,hc,sub_self,zero_sub,neg_smul] at hIBP
  rw [intervalIntegral.integral_neg,neg_neg] at hIBP
  exact ⟨hI,hIBP.symm⟩

theorem radial_flux_identities {P : Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R) (hp : ∀ θ,0<R θ)
    (hc : R Real.pi=R (-Real.pi)) :
    IntervalIntegrable (flux P (RadialDomain.contour R)) volume (-Real.pi) Real.pi ∧
      (∫ θ in -Real.pi..Real.pi,flux P (RadialDomain.contour R) θ)=0 ∧
      IntervalIntegrable (fun θ => flux P (RadialDomain.contour R) θ • RadialDomain.contour R θ)
        volume (-Real.pi) Real.pi ∧
      IntegrableOn (fun y => perp (gradient P y)) (RadialDomain.domain R) volume ∧
      (∫ θ in -Real.pi..Real.pi,flux P (RadialDomain.contour R) θ • RadialDomain.contour R θ)=
        ∫ y in RadialDomain.domain R,perp (gradient P y) := by
  have hcont := RadialDomain.contDiff_contour hR
  have hclose : RadialDomain.contour R Real.pi=RadialDomain.contour R (-Real.pi) := by
    simp [RadialDomain.contour,hc,Euler.kernelCircle]
  have hz := closed_flux hP hcont (-Real.pi) Real.pi hclose
  have hf := closed_first_flux hP hcont (-Real.pi) Real.pi hclose
  have hg := RadialDomain.integral_perp_gradient hP hR hp hc
  exact ⟨hz.1,hz.2,hf.1,hg.1,hf.2.trans hg.2.symm⟩

end EulerLean.Patch.RadialStreamFlux
