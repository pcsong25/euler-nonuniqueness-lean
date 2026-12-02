/-
Actual boundary fluxes determine the infinitesimal source constraints
(7.14). Absolutely summable real Fourier coefficients reconstruct actual
continuous real profiles and rates. Genuine interval integrability and
summable convolution products precede Fourier recovery. Zero scalar mass
flux gives the zero-mode tangent equation; zero vector first-moment flux
gives the -1 equation and actual conjugate symmetry gives +1. These are
conditional flux-to-coefficient identities, not a contour evolution or an
assumed physical tangency certificate.
-/
import EulerLean.Patch.RadialCenteredStreamFlux
import EulerLean.Patch.WienerAreaTangentUniqueness

noncomputable section
namespace EulerLean.Patch.RadialFluxFourier
open Set Filter MeasureTheory Complex Euler FourierReconstruction FourierAngularDerivative
open FourierReconstructionProduct FourierRadialConstraints WienerConvolution
open scoped Topology
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "Haar" => (AddCircle.haarAddCircle : Measure 𝕋)

theorem boundary_products_integrable (f g : ℤ → ℂ) :
    IntervalIntegrable (fun θ => profile f θ*(angular g θ).re) volume (-Real.pi) Real.pi ∧
    IntervalIntegrable (fun θ => ((profile f θ)^2*(angular g θ).re) • kernelCircle 1 θ)
      volume (-Real.pi) Real.pi := by
  have hS := (continuous_profile f).mul (Complex.continuous_re.comp (continuous_angular g))
  have hV := (((continuous_profile f).pow 2).mul
    (Complex.continuous_re.comp (continuous_angular g))).smul (continuous_kernelCircle 1)
  exact ⟨hS.intervalIntegrable _ _,hV.intervalIntegrable _ _⟩

theorem coefficient_mass_product {f g : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hg : Summable (fun m => ‖g m‖)) (m : ℤ) :
    fourierCoeff (fun x:𝕋 => (1+reconstruct f x)*reconstruct g x) m=
      g m+convolution f g m := by
  have hfg := (summable_norm_convolution hf hg).1
  have he : (fun x:𝕋 => (1+reconstruct f x)*reconstruct g x)=
      (reconstruct g:𝕋→ℂ)+(reconstruct (convolution f g):𝕋→ℂ) := by
    funext x
    rw [reconstruct_convolution hf hg]
    simp only [Pi.add_apply,ContinuousMap.mul_apply]
    ring
  rw [he,fourierCoeff.add (integrable_reconstruct hg) (integrable_reconstruct hfg)]
  simp only [Pi.add_apply,fourierCoeff_reconstruct hg,fourierCoeff_reconstruct hfg]

theorem coefficient_first_product {f g : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hg : Summable (fun m => ‖g m‖)) (m : ℤ) :
    fourierCoeff (fun x:𝕋 => (1+reconstruct f x)^2*reconstruct g x) m=
      g m+2*convolution f g m+convolution f (convolution f g) m := by
  have hfg := (summable_norm_convolution hf hg).1
  have hffg := (summable_norm_convolution hf hfg).1
  have he : (fun x:𝕋 => (1+reconstruct f x)^2*reconstruct g x)=
      ((reconstruct g:𝕋→ℂ)+(fun x:𝕋 => 2*reconstruct (convolution f g) x))+
        (reconstruct (convolution f (convolution f g)):𝕋→ℂ) := by
    funext x
    rw [reconstruct_convolution hf hfg,reconstruct_convolution hf hg]
    simp only [Pi.add_apply,ContinuousMap.mul_apply]
    ring
  rw [he,fourierCoeff.add ((integrable_reconstruct hg).add ((integrable_reconstruct hfg).const_mul 2))
    (integrable_reconstruct hffg),fourierCoeff.add (integrable_reconstruct hg)
      ((integrable_reconstruct hfg).const_mul 2)]
  simp only [Pi.add_apply,fourierCoeff.const_mul,fourierCoeff_reconstruct hg,
    fourierCoeff_reconstruct hfg,fourierCoeff_reconstruct hffg]

theorem mass_flux_zero {f g : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hg : Summable (fun m => ‖g m‖)) (hfr : ∀ m,f (-m)=star (f m))
    (hgr : ∀ m,g (-m)=star (g m))
    (hz : (∫ θ in -Real.pi..Real.pi,profile f θ*(angular g θ).re)=0) :
    g 0+convolution f g 0=0 := by
  let G : C(𝕋,ℂ) := ⟨fun x => (1+reconstruct f x)*reconstruct g x,
    (continuous_const.add (reconstruct f).continuous).mul (reconstruct g).continuous⟩
  have hi := integral_character G 0
  simp only [neg_zero,fourier_zero,one_mul] at hi
  have he : (∫ θ in -Real.pi..Real.pi,G (θ:𝕋))=0 := by
    calc
      _ = ((∫ θ in -Real.pi..Real.pi,profile f θ*(angular g θ).re:ℝ):ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        apply intervalIntegral.integral_congr
        intro θ _
        dsimp only [G,ContinuousMap.coe_mk]
        rw [Complex.ofReal_mul,profile_complex hf hfr]
        exact congrArg (fun a:ℂ => (1+reconstruct f (θ:𝕋))*a) (real_reconstruct hg hgr (θ:𝕋)).symm
      _ = 0 := by rw [hz,Complex.ofReal_zero]
  rw [he] at hi
  have hc : fourierCoeff G 0=0 :=
    (smul_eq_zero.mp hi.symm).resolve_left Real.two_pi_pos.ne'
  exact (coefficient_mass_product hf hg 0).symm.trans hc

theorem first_flux_zero {f g : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hg : Summable (fun m => ‖g m‖)) (hfr : ∀ m,f (-m)=star (f m))
    (hgr : ∀ m,g (-m)=star (g m))
    (hz : (∫ θ in -Real.pi..Real.pi,((profile f θ)^2*(angular g θ).re) • kernelCircle 1 θ)=0) :
    g (-1)+2*convolution f g (-1)+convolution f (convolution f g) (-1)=0 := by
  let G : C(𝕋,ℂ) := ⟨fun x => (1+reconstruct f x)^2*reconstruct g x,
    ((continuous_const.add (reconstruct f).continuous).pow 2).mul (reconstruct g).continuous⟩
  have hi := integral_character G (-1)
  norm_num only [neg_neg] at hi
  have he : (∫ θ in -Real.pi..Real.pi,fourier 1 (θ:𝕋)*G (θ:𝕋))=0 := by
    calc
      _ = ∫ θ in -Real.pi..Real.pi,((profile f θ)^2*(angular g θ).re) • kernelCircle 1 θ := by
        apply intervalIntegral.integral_congr
        intro θ _
        dsimp only [G,ContinuousMap.coe_mk]
        rw [kernelCircle_one_fourier,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,
          profile_complex hf hfr]
        change _ = ((1+reconstruct f (θ:𝕋))^2*((reconstruct g (θ:𝕋)).re:ℂ))*fourier 1 (θ:𝕋)
        rw [real_reconstruct hg hgr]
        ring
      _ = 0 := hz
  rw [he] at hi
  have hc : fourierCoeff G (-1)=0 :=
    (smul_eq_zero.mp hi.symm).resolve_left Real.two_pi_pos.ne'
  exact (coefficient_first_product hf hg (-1)).symm.trans hc

theorem low_tangent_equations {f g : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hg : Summable (fun m => ‖g m‖)) (hfr : ∀ m,f (-m)=star (f m))
    (hgr : ∀ m,g (-m)=star (g m))
    (hmass : (∫ θ in -Real.pi..Real.pi,profile f θ*(angular g θ).re)=0)
    (hfirst : (∫ θ in -Real.pi..Real.pi,((profile f θ)^2*(angular g θ).re) • kernelCircle 1 θ)=0) :
    g 0= -convolution f g 0 ∧ ∀m:ℤ,m= -1 ∨ m=1 →
      g m= -2*convolution f g m-convolution f (convolution f g) m := by
  have hzero := mass_flux_zero hf hg hfr hgr hmass
  have hneg := first_flux_zero hf hg hfr hgr hfirst
  have hfg := (summable_norm_convolution hf hg).1
  have hrfg := ChartAreaNormalRemainder.convolution_reality hf hg hfr hgr
  have hrffg := ChartAreaNormalRemainder.convolution_reality hf hfg hfr hrfg
  have hpos : g 1+2*convolution f g 1+convolution f (convolution f g) 1=0 := by
    calc
      _ = star (g (-1)+2*convolution f g (-1)+convolution f (convolution f g) (-1)) := by
        simp only [star_add,star_mul,star_ofNat]
        rw [← hgr (-1),← hrfg (-1),← hrffg (-1)]
        norm_num; ring
      _ = 0 := by rw [hneg,star_zero]
  refine ⟨by linear_combination hzero,?_⟩
  intro m hm
  rcases hm with rfl|rfl
  · linear_combination hneg
  · linear_combination hpos

end EulerLean.Patch.RadialFluxFourier
